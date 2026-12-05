import KernelAtlas.X.SC175.ReplaySteps
import KernelAtlas.X.SC175.L2Data
import KernelAtlas.X.SC175.HintData.Cell05_08
import KernelAtlas.Tangent2L
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay05_08
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

private theorem prepend {f : CT → List ℕ → Option (List ℕ)} {v : CT} {vs : List CT} {start next final : List ℕ}
    (first : f v start = some next) (rest : allH vs f next = some final) :
    allH (v::vs) f start = some final := by
  change (f v start).bind (allH vs f) = some final
  rw [first]
  exact rest

private noncomputable def run_root (v : CT) : List ℕ → Option (List ℕ) :=
  top4L cfg t2cfg (leafLH labs2 labT2 408) (((cfg.W0.add T1_5.v).add T2_8.v).add v.v) T1_5 T2_8 v L4 L5

private theorem ok_root_0 : run_root T3_0 suffix0 = some suffix14 := by decide +kernel

private theorem ok_root_1 : run_root T3_1 suffix14 = some suffix39 := by decide +kernel

private theorem ok_root_2 : run_root T3_2 suffix39 = some suffix51 := by decide +kernel

private theorem ok_root_3 : run_root T3_3 suffix51 = some suffix56 := by decide +kernel

private theorem ok_root_4 : run_root T3_4 suffix56 = some suffix62 := by decide +kernel

private theorem ok_root_5 : run_root T3_5 suffix62 = some suffix73 := by decide +kernel

private theorem ok_root_6 : run_root T3_6 suffix73 = some suffix93 := by decide +kernel

private theorem ok_root_7 : run_root T3_7 suffix93 = some suffix146 := by decide +kernel

private noncomputable def run_root_8 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_5.v).add T2_8.v).add T3_8.v).add v.v) T1_5 T2_8 T3_8 v L5

private theorem ok_root_8_0 : run_root_8 T4_0 suffix146 = some suffix148 := by decide +kernel

private theorem ok_root_8_1 : run_root_8 T4_1 suffix148 = some suffix168 := by decide +kernel

private theorem ok_root_8_2 : run_root_8 T4_2 suffix168 = some suffix174 := by decide +kernel

private theorem ok_root_8_3 : run_root_8 T4_3 suffix174 = some suffix177 := by decide +kernel

private theorem ok_root_8_4 : run_root_8 T4_4 suffix177 = some suffix179 := by decide +kernel

private theorem ok_root_8_5 : run_root_8 T4_5 suffix179 = some suffix181 := by decide +kernel

private theorem ok_root_8_6 : run_root_8 T4_6 suffix181 = some suffix198 := by decide +kernel

private noncomputable def run_root_8_7 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_5.v).add T2_8.v).add T3_8.v).add T4_7.v).add v.v) T1_5 T2_8 T3_8 T4_7 v

private theorem ok_root_8_7_0 : run_root_8_7 T5_0 suffix198 = some suffix199 := by decide +kernel

private theorem ok_root_8_7_1 : run_root_8_7 T5_1 suffix199 = some suffix200 := by decide +kernel

private theorem ok_root_8_7_2 : run_root_8_7 T5_2 suffix200 = some suffix201 := by decide +kernel

private theorem ok_root_8_7_3 : run_root_8_7 T5_3 suffix201 = some suffix207 := by decide +kernel

private theorem ok_root_8_7_4_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_8.l.v).add T3_8.l.v).add T4_7.l.v).add T5_4.l.v) T1_5.l T2_8.l T3_8.l T4_7.l T5_4.l suffix208 = some suffix228 := by decide +kernel

private theorem ok_root_8_7_4_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_8.l.v).add T3_8.l.v).add T4_7.l.v).add T5_4.r.v) T1_5.l T2_8.l T3_8.l T4_7.l T5_4.r suffix228 = some suffix276 := by decide +kernel

private theorem ok_root_8_7_4_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_8.l.v).add T3_8.l.v).add T4_7.r.v).add T5_4.l.v) T1_5.l T2_8.l T3_8.l T4_7.r T5_4.l suffix276 = some suffix278 := by decide +kernel

private theorem ok_root_8_7_4_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_8.l.v).add T3_8.l.v).add T4_7.r.v).add T5_4.r.v) T1_5.l T2_8.l T3_8.l T4_7.r T5_4.r suffix278 = some suffix321 := by decide +kernel

private theorem ok_root_8_7_4_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_8.l.v).add T3_8.r.v).add T4_7.l.v).add T5_4.l.v) T1_5.l T2_8.l T3_8.r T4_7.l T5_4.l suffix321 = some suffix443 := by decide +kernel

private theorem ok_root_8_7_4_b5_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.l.l.v).add T3_8.r.l.v).add T4_7.l.l.v).add T5_4.r.l.v) T1_5.l.l T2_8.l.l T3_8.r.l T4_7.l.l T5_4.r.l suffix444 = some suffix445 := by decide +kernel

private theorem ok_root_8_7_4_b5_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.l.l.v).add T3_8.r.l.v).add T4_7.l.l.v).add T5_4.r.r.v) T1_5.l.l T2_8.l.l T3_8.r.l T4_7.l.l T5_4.r.r suffix445 = some suffix446 := by decide +kernel

private theorem ok_root_8_7_4_b5_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.l.l.v).add T3_8.r.l.v).add T4_7.l.r.v).add T5_4.r.l.v) T1_5.l.l T2_8.l.l T3_8.r.l T4_7.l.r T5_4.r.l suffix446 = some suffix479 := by decide +kernel

private theorem ok_root_8_7_4_b5_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.l.l.v).add T3_8.r.l.v).add T4_7.l.r.v).add T5_4.r.r.v) T1_5.l.l T2_8.l.l T3_8.r.l T4_7.l.r T5_4.r.r suffix479 = some suffix512 := by decide +kernel

private theorem ok_root_8_7_4_b5_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.l.l.v).add T3_8.r.r.v).add T4_7.l.l.v).add T5_4.r.l.v) T1_5.l.l T2_8.l.l T3_8.r.r T4_7.l.l T5_4.r.l suffix512 = some suffix513 := by decide +kernel

private theorem ok_root_8_7_4_b5_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.l.l.v).add T3_8.r.r.v).add T4_7.l.l.v).add T5_4.r.r.v) T1_5.l.l T2_8.l.l T3_8.r.r T4_7.l.l T5_4.r.r suffix513 = some suffix514 := by decide +kernel

private theorem ok_root_8_7_4_b5_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.l.l.v).add T3_8.r.r.v).add T4_7.l.r.v).add T5_4.r.l.v) T1_5.l.l T2_8.l.l T3_8.r.r T4_7.l.r T5_4.r.l suffix514 = some suffix547 := by decide +kernel

private theorem ok_root_8_7_4_b5_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.l.l.v).add T3_8.r.r.v).add T4_7.l.r.v).add T5_4.r.r.v) T1_5.l.l T2_8.l.l T3_8.r.r T4_7.l.r T5_4.r.r suffix547 = some suffix580 := by decide +kernel

private theorem ok_root_8_7_4_b5_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.l.r.v).add T3_8.r.l.v).add T4_7.l.l.v).add T5_4.r.l.v) T1_5.l.l T2_8.l.r T3_8.r.l T4_7.l.l T5_4.r.l suffix580 = some suffix581 := by decide +kernel

private theorem ok_root_8_7_4_b5_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.l.r.v).add T3_8.r.l.v).add T4_7.l.l.v).add T5_4.r.r.v) T1_5.l.l T2_8.l.r T3_8.r.l T4_7.l.l T5_4.r.r suffix581 = some suffix582 := by decide +kernel

private theorem ok_root_8_7_4_b5_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.l.r.v).add T3_8.r.l.v).add T4_7.l.r.v).add T5_4.r.l.v) T1_5.l.l T2_8.l.r T3_8.r.l T4_7.l.r T5_4.r.l suffix582 = some suffix599 := by decide +kernel

private theorem ok_root_8_7_4_b5_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.l.r.v).add T3_8.r.l.v).add T4_7.l.r.v).add T5_4.r.r.v) T1_5.l.l T2_8.l.r T3_8.r.l T4_7.l.r T5_4.r.r suffix599 = some suffix600 := by decide +kernel

private theorem ok_root_8_7_4_b5_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.l.r.v).add T3_8.r.r.v).add T4_7.l.l.v).add T5_4.r.l.v) T1_5.l.l T2_8.l.r T3_8.r.r T4_7.l.l T5_4.r.l suffix600 = some suffix601 := by decide +kernel

private theorem ok_root_8_7_4_b5_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.l.r.v).add T3_8.r.r.v).add T4_7.l.l.v).add T5_4.r.r.v) T1_5.l.l T2_8.l.r T3_8.r.r T4_7.l.l T5_4.r.r suffix601 = some suffix602 := by decide +kernel

private theorem ok_root_8_7_4_b5_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.l.r.v).add T3_8.r.r.v).add T4_7.l.r.v).add T5_4.r.l.v) T1_5.l.l T2_8.l.r T3_8.r.r T4_7.l.r T5_4.r.l suffix602 = some suffix627 := by decide +kernel

private theorem ok_root_8_7_4_b5_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.l.r.v).add T3_8.r.r.v).add T4_7.l.r.v).add T5_4.r.r.v) T1_5.l.l T2_8.l.r T3_8.r.r T4_7.l.r T5_4.r.r suffix627 = some suffix628 := by decide +kernel

private theorem ok_root_8_7_4_b5_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.l.l.v).add T3_8.r.l.v).add T4_7.l.l.v).add T5_4.r.l.v) T1_5.l.r T2_8.l.l T3_8.r.l T4_7.l.l T5_4.r.l suffix628 = some suffix629 := by decide +kernel

private theorem ok_root_8_7_4_b5_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.l.l.v).add T3_8.r.l.v).add T4_7.l.l.v).add T5_4.r.r.v) T1_5.l.r T2_8.l.l T3_8.r.l T4_7.l.l T5_4.r.r suffix629 = some suffix630 := by decide +kernel

private theorem ok_root_8_7_4_b5_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.l.l.v).add T3_8.r.l.v).add T4_7.l.r.v).add T5_4.r.l.v) T1_5.l.r T2_8.l.l T3_8.r.l T4_7.l.r T5_4.r.l suffix630 = some suffix659 := by decide +kernel

private theorem ok_root_8_7_4_b5_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.l.l.v).add T3_8.r.l.v).add T4_7.l.r.v).add T5_4.r.r.v) T1_5.l.r T2_8.l.l T3_8.r.l T4_7.l.r T5_4.r.r suffix659 = some suffix683 := by decide +kernel

private theorem ok_root_8_7_4_b5_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.l.l.v).add T3_8.r.r.v).add T4_7.l.l.v).add T5_4.r.l.v) T1_5.l.r T2_8.l.l T3_8.r.r T4_7.l.l T5_4.r.l suffix683 = some suffix684 := by decide +kernel

private theorem ok_root_8_7_4_b5_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.l.l.v).add T3_8.r.r.v).add T4_7.l.l.v).add T5_4.r.r.v) T1_5.l.r T2_8.l.l T3_8.r.r T4_7.l.l T5_4.r.r suffix684 = some suffix685 := by decide +kernel

private theorem ok_root_8_7_4_b5_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.l.l.v).add T3_8.r.r.v).add T4_7.l.r.v).add T5_4.r.l.v) T1_5.l.r T2_8.l.l T3_8.r.r T4_7.l.r T5_4.r.l suffix685 = some suffix712 := by decide +kernel

private theorem ok_root_8_7_4_b5_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.l.l.v).add T3_8.r.r.v).add T4_7.l.r.v).add T5_4.r.r.v) T1_5.l.r T2_8.l.l T3_8.r.r T4_7.l.r T5_4.r.r suffix712 = some suffix735 := by decide +kernel

private theorem ok_root_8_7_4_b5_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.l.r.v).add T3_8.r.l.v).add T4_7.l.l.v).add T5_4.r.l.v) T1_5.l.r T2_8.l.r T3_8.r.l T4_7.l.l T5_4.r.l suffix735 = some suffix736 := by decide +kernel

private theorem ok_root_8_7_4_b5_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.l.r.v).add T3_8.r.l.v).add T4_7.l.l.v).add T5_4.r.r.v) T1_5.l.r T2_8.l.r T3_8.r.l T4_7.l.l T5_4.r.r suffix736 = some suffix736 := by decide +kernel

private theorem ok_root_8_7_4_b5_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.l.r.v).add T3_8.r.l.v).add T4_7.l.r.v).add T5_4.r.l.v) T1_5.l.r T2_8.l.r T3_8.r.l T4_7.l.r T5_4.r.l suffix736 = some suffix746 := by decide +kernel

private theorem ok_root_8_7_4_b5_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.l.r.v).add T3_8.r.l.v).add T4_7.l.r.v).add T5_4.r.r.v) T1_5.l.r T2_8.l.r T3_8.r.l T4_7.l.r T5_4.r.r suffix746 = some suffix751 := by decide +kernel

private theorem ok_root_8_7_4_b5_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.l.r.v).add T3_8.r.r.v).add T4_7.l.l.v).add T5_4.r.l.v) T1_5.l.r T2_8.l.r T3_8.r.r T4_7.l.l T5_4.r.l suffix751 = some suffix752 := by decide +kernel

private theorem ok_root_8_7_4_b5_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.l.r.v).add T3_8.r.r.v).add T4_7.l.l.v).add T5_4.r.r.v) T1_5.l.r T2_8.l.r T3_8.r.r T4_7.l.l T5_4.r.r suffix752 = some suffix752 := by decide +kernel

private theorem ok_root_8_7_4_b5_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.l.r.v).add T3_8.r.r.v).add T4_7.l.r.v).add T5_4.r.l.v) T1_5.l.r T2_8.l.r T3_8.r.r T4_7.l.r T5_4.r.l suffix752 = some suffix771 := by decide +kernel

private theorem ok_root_8_7_4_b5_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.l.r.v).add T3_8.r.r.v).add T4_7.l.r.v).add T5_4.r.r.v) T1_5.l.r T2_8.l.r T3_8.r.r T4_7.l.r T5_4.r.r suffix771 = some suffix785 := by decide +kernel

private theorem ok_root_8_7_4_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_8.l.v).add T3_8.r.v).add T4_7.l.v).add T5_4.r.v) T1_5.l T2_8.l T3_8.r T4_7.l T5_4.r suffix443 = some suffix785 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_5.l T2_8.l T3_8.r T4_7.l T5_4.r suffix444 = some suffix785
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix628)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix580)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix512)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix446)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix445)
            · exact ok_root_8_7_4_b5_b0
            · exact ok_root_8_7_4_b5_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix479)
            · exact ok_root_8_7_4_b5_b2
            · exact ok_root_8_7_4_b5_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix514)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix513)
            · exact ok_root_8_7_4_b5_b4
            · exact ok_root_8_7_4_b5_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix547)
            · exact ok_root_8_7_4_b5_b6
            · exact ok_root_8_7_4_b5_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix600)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix582)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix581)
            · exact ok_root_8_7_4_b5_b8
            · exact ok_root_8_7_4_b5_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix599)
            · exact ok_root_8_7_4_b5_b10
            · exact ok_root_8_7_4_b5_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix602)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix601)
            · exact ok_root_8_7_4_b5_b12
            · exact ok_root_8_7_4_b5_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix627)
            · exact ok_root_8_7_4_b5_b14
            · exact ok_root_8_7_4_b5_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix735)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix683)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix630)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix629)
            · exact ok_root_8_7_4_b5_b16
            · exact ok_root_8_7_4_b5_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix659)
            · exact ok_root_8_7_4_b5_b18
            · exact ok_root_8_7_4_b5_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix685)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix684)
            · exact ok_root_8_7_4_b5_b20
            · exact ok_root_8_7_4_b5_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix712)
            · exact ok_root_8_7_4_b5_b22
            · exact ok_root_8_7_4_b5_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix751)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix736)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix736)
            · exact ok_root_8_7_4_b5_b24
            · exact ok_root_8_7_4_b5_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix746)
            · exact ok_root_8_7_4_b5_b26
            · exact ok_root_8_7_4_b5_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix752)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix752)
            · exact ok_root_8_7_4_b5_b28
            · exact ok_root_8_7_4_b5_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix771)
            · exact ok_root_8_7_4_b5_b30
            · exact ok_root_8_7_4_b5_b31

private theorem ok_root_8_7_4_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_8.l.v).add T3_8.r.v).add T4_7.r.v).add T5_4.l.v) T1_5.l T2_8.l T3_8.r T4_7.r T5_4.l suffix785 = some suffix927 := by decide +kernel

private theorem ok_root_8_7_4_b7_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.l.l.v).add T3_8.r.l.v).add T4_7.r.l.v).add T5_4.r.l.v) T1_5.l.l T2_8.l.l T3_8.r.l T4_7.r.l T5_4.r.l suffix928 = some suffix961 := by decide +kernel

private theorem ok_root_8_7_4_b7_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.l.l.v).add T3_8.r.l.v).add T4_7.r.l.v).add T5_4.r.r.v) T1_5.l.l T2_8.l.l T3_8.r.l T4_7.r.l T5_4.r.r suffix961 = some suffix994 := by decide +kernel

private theorem ok_root_8_7_4_b7_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.l.l.v).add T3_8.r.l.v).add T4_7.r.r.v).add T5_4.r.l.v) T1_5.l.l T2_8.l.l T3_8.r.l T4_7.r.r T5_4.r.l suffix994 = some suffix1023 := by decide +kernel

private theorem ok_root_8_7_4_b7_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.l.l.v).add T3_8.r.l.v).add T4_7.r.r.v).add T5_4.r.r.v) T1_5.l.l T2_8.l.l T3_8.r.l T4_7.r.r T5_4.r.r suffix1023 = some suffix1056 := by decide +kernel

private theorem ok_root_8_7_4_b7_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.l.l.v).add T3_8.r.r.v).add T4_7.r.l.v).add T5_4.r.l.v) T1_5.l.l T2_8.l.l T3_8.r.r T4_7.r.l T5_4.r.l suffix1056 = some suffix1089 := by decide +kernel

private theorem ok_root_8_7_4_b7_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.l.l.v).add T3_8.r.r.v).add T4_7.r.l.v).add T5_4.r.r.v) T1_5.l.l T2_8.l.l T3_8.r.r T4_7.r.l T5_4.r.r suffix1089 = some suffix1122 := by decide +kernel

private theorem ok_root_8_7_4_b7_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.l.l.v).add T3_8.r.r.v).add T4_7.r.r.v).add T5_4.r.l.v) T1_5.l.l T2_8.l.l T3_8.r.r T4_7.r.r T5_4.r.l suffix1122 = some suffix1155 := by decide +kernel

private theorem ok_root_8_7_4_b7_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.l.l.v).add T3_8.r.r.v).add T4_7.r.r.v).add T5_4.r.r.v) T1_5.l.l T2_8.l.l T3_8.r.r T4_7.r.r T5_4.r.r suffix1155 = some suffix1188 := by decide +kernel

private theorem ok_root_8_7_4_b7_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.l.r.v).add T3_8.r.l.v).add T4_7.r.l.v).add T5_4.r.l.v) T1_5.l.l T2_8.l.r T3_8.r.l T4_7.r.l T5_4.r.l suffix1188 = some suffix1213 := by decide +kernel

private theorem ok_root_8_7_4_b7_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.l.r.v).add T3_8.r.l.v).add T4_7.r.l.v).add T5_4.r.r.v) T1_5.l.l T2_8.l.r T3_8.r.l T4_7.r.l T5_4.r.r suffix1213 = some suffix1238 := by decide +kernel

private theorem ok_root_8_7_4_b7_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.l.r.v).add T3_8.r.l.v).add T4_7.r.r.v).add T5_4.r.l.v) T1_5.l.l T2_8.l.r T3_8.r.l T4_7.r.r T5_4.r.l suffix1238 = some suffix1239 := by decide +kernel

private theorem ok_root_8_7_4_b7_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.l.r.v).add T3_8.r.l.v).add T4_7.r.r.v).add T5_4.r.r.v) T1_5.l.l T2_8.l.r T3_8.r.l T4_7.r.r T5_4.r.r suffix1239 = some suffix1264 := by decide +kernel

private theorem ok_root_8_7_4_b7_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.l.r.v).add T3_8.r.r.v).add T4_7.r.l.v).add T5_4.r.l.v) T1_5.l.l T2_8.l.r T3_8.r.r T4_7.r.l T5_4.r.l suffix1264 = some suffix1297 := by decide +kernel

private theorem ok_root_8_7_4_b7_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.l.r.v).add T3_8.r.r.v).add T4_7.r.l.v).add T5_4.r.r.v) T1_5.l.l T2_8.l.r T3_8.r.r T4_7.r.l T5_4.r.r suffix1297 = some suffix1330 := by decide +kernel

private theorem ok_root_8_7_4_b7_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.l.r.v).add T3_8.r.r.v).add T4_7.r.r.v).add T5_4.r.l.v) T1_5.l.l T2_8.l.r T3_8.r.r T4_7.r.r T5_4.r.l suffix1330 = some suffix1363 := by decide +kernel

private theorem ok_root_8_7_4_b7_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.l.r.v).add T3_8.r.r.v).add T4_7.r.r.v).add T5_4.r.r.v) T1_5.l.l T2_8.l.r T3_8.r.r T4_7.r.r T5_4.r.r suffix1363 = some suffix1396 := by decide +kernel

private theorem ok_root_8_7_4_b7_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.l.l.v).add T3_8.r.l.v).add T4_7.r.l.v).add T5_4.r.l.v) T1_5.l.r T2_8.l.l T3_8.r.l T4_7.r.l T5_4.r.l suffix1396 = some suffix1427 := by decide +kernel

private theorem ok_root_8_7_4_b7_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.l.l.v).add T3_8.r.l.v).add T4_7.r.l.v).add T5_4.r.r.v) T1_5.l.r T2_8.l.l T3_8.r.l T4_7.r.l T5_4.r.r suffix1427 = some suffix1460 := by decide +kernel

private theorem ok_root_8_7_4_b7_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.l.l.v).add T3_8.r.l.v).add T4_7.r.r.v).add T5_4.r.l.v) T1_5.l.r T2_8.l.l T3_8.r.l T4_7.r.r T5_4.r.l suffix1460 = some suffix1471 := by decide +kernel

private theorem ok_root_8_7_4_b7_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.l.l.v).add T3_8.r.l.v).add T4_7.r.r.v).add T5_4.r.r.v) T1_5.l.r T2_8.l.l T3_8.r.l T4_7.r.r T5_4.r.r suffix1471 = some suffix1502 := by decide +kernel

private theorem ok_root_8_7_4_b7_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.l.l.v).add T3_8.r.r.v).add T4_7.r.l.v).add T5_4.r.l.v) T1_5.l.r T2_8.l.l T3_8.r.r T4_7.r.l T5_4.r.l suffix1502 = some suffix1535 := by decide +kernel

private theorem ok_root_8_7_4_b7_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.l.l.v).add T3_8.r.r.v).add T4_7.r.l.v).add T5_4.r.r.v) T1_5.l.r T2_8.l.l T3_8.r.r T4_7.r.l T5_4.r.r suffix1535 = some suffix1568 := by decide +kernel

private theorem ok_root_8_7_4_b7_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.l.l.v).add T3_8.r.r.v).add T4_7.r.r.v).add T5_4.r.l.v) T1_5.l.r T2_8.l.l T3_8.r.r T4_7.r.r T5_4.r.l suffix1568 = some suffix1599 := by decide +kernel

private theorem ok_root_8_7_4_b7_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.l.l.v).add T3_8.r.r.v).add T4_7.r.r.v).add T5_4.r.r.v) T1_5.l.r T2_8.l.l T3_8.r.r T4_7.r.r T5_4.r.r suffix1599 = some suffix1632 := by decide +kernel

private theorem ok_root_8_7_4_b7_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.l.r.v).add T3_8.r.l.v).add T4_7.r.l.v).add T5_4.r.l.v) T1_5.l.r T2_8.l.r T3_8.r.l T4_7.r.l T5_4.r.l suffix1632 = some suffix1649 := by decide +kernel

private theorem ok_root_8_7_4_b7_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.l.r.v).add T3_8.r.l.v).add T4_7.r.l.v).add T5_4.r.r.v) T1_5.l.r T2_8.l.r T3_8.r.l T4_7.r.l T5_4.r.r suffix1649 = some suffix1672 := by decide +kernel

private theorem ok_root_8_7_4_b7_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.l.r.v).add T3_8.r.l.v).add T4_7.r.r.v).add T5_4.r.l.v) T1_5.l.r T2_8.l.r T3_8.r.l T4_7.r.r T5_4.r.l suffix1672 = some suffix1677 := by decide +kernel

private theorem ok_root_8_7_4_b7_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.l.r.v).add T3_8.r.l.v).add T4_7.r.r.v).add T5_4.r.r.v) T1_5.l.r T2_8.l.r T3_8.r.l T4_7.r.r T5_4.r.r suffix1677 = some suffix1698 := by decide +kernel

private theorem ok_root_8_7_4_b7_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.l.r.v).add T3_8.r.r.v).add T4_7.r.l.v).add T5_4.r.l.v) T1_5.l.r T2_8.l.r T3_8.r.r T4_7.r.l T5_4.r.l suffix1698 = some suffix1731 := by decide +kernel

private theorem ok_root_8_7_4_b7_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.l.r.v).add T3_8.r.r.v).add T4_7.r.l.v).add T5_4.r.r.v) T1_5.l.r T2_8.l.r T3_8.r.r T4_7.r.l T5_4.r.r suffix1731 = some suffix1764 := by decide +kernel

private theorem ok_root_8_7_4_b7_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.l.r.v).add T3_8.r.r.v).add T4_7.r.r.v).add T5_4.r.l.v) T1_5.l.r T2_8.l.r T3_8.r.r T4_7.r.r T5_4.r.l suffix1764 = some suffix1793 := by decide +kernel

private theorem ok_root_8_7_4_b7_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.l.r.v).add T3_8.r.r.v).add T4_7.r.r.v).add T5_4.r.r.v) T1_5.l.r T2_8.l.r T3_8.r.r T4_7.r.r T5_4.r.r suffix1793 = some suffix1826 := by decide +kernel

private theorem ok_root_8_7_4_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_8.l.v).add T3_8.r.v).add T4_7.r.v).add T5_4.r.v) T1_5.l T2_8.l T3_8.r T4_7.r T5_4.r suffix927 = some suffix1826 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_5.l T2_8.l T3_8.r T4_7.r T5_4.r suffix928 = some suffix1826
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1396)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1188)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1056)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix994)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix961)
            · exact ok_root_8_7_4_b7_b0
            · exact ok_root_8_7_4_b7_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1023)
            · exact ok_root_8_7_4_b7_b2
            · exact ok_root_8_7_4_b7_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1122)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1089)
            · exact ok_root_8_7_4_b7_b4
            · exact ok_root_8_7_4_b7_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1155)
            · exact ok_root_8_7_4_b7_b6
            · exact ok_root_8_7_4_b7_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1264)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1238)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1213)
            · exact ok_root_8_7_4_b7_b8
            · exact ok_root_8_7_4_b7_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1239)
            · exact ok_root_8_7_4_b7_b10
            · exact ok_root_8_7_4_b7_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1330)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1297)
            · exact ok_root_8_7_4_b7_b12
            · exact ok_root_8_7_4_b7_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1363)
            · exact ok_root_8_7_4_b7_b14
            · exact ok_root_8_7_4_b7_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1632)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1502)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1460)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1427)
            · exact ok_root_8_7_4_b7_b16
            · exact ok_root_8_7_4_b7_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1471)
            · exact ok_root_8_7_4_b7_b18
            · exact ok_root_8_7_4_b7_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1568)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1535)
            · exact ok_root_8_7_4_b7_b20
            · exact ok_root_8_7_4_b7_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1599)
            · exact ok_root_8_7_4_b7_b22
            · exact ok_root_8_7_4_b7_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1698)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1672)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1649)
            · exact ok_root_8_7_4_b7_b24
            · exact ok_root_8_7_4_b7_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1677)
            · exact ok_root_8_7_4_b7_b26
            · exact ok_root_8_7_4_b7_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1764)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1731)
            · exact ok_root_8_7_4_b7_b28
            · exact ok_root_8_7_4_b7_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1793)
            · exact ok_root_8_7_4_b7_b30
            · exact ok_root_8_7_4_b7_b31

private theorem ok_root_8_7_4_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_8.r.v).add T3_8.l.v).add T4_7.l.v).add T5_4.l.v) T1_5.l T2_8.r T3_8.l T4_7.l T5_4.l suffix1826 = some suffix1827 := by decide +kernel

private theorem ok_root_8_7_4_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_8.r.v).add T3_8.l.v).add T4_7.l.v).add T5_4.r.v) T1_5.l T2_8.r T3_8.l T4_7.l T5_4.r suffix1827 = some suffix1828 := by decide +kernel

private theorem ok_root_8_7_4_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_8.r.v).add T3_8.l.v).add T4_7.r.v).add T5_4.l.v) T1_5.l T2_8.r T3_8.l T4_7.r T5_4.l suffix1828 = some suffix1828 := by decide +kernel

private theorem ok_root_8_7_4_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_8.r.v).add T3_8.l.v).add T4_7.r.v).add T5_4.r.v) T1_5.l T2_8.r T3_8.l T4_7.r T5_4.r suffix1828 = some suffix1829 := by decide +kernel

private theorem ok_root_8_7_4_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_8.r.v).add T3_8.r.v).add T4_7.l.v).add T5_4.l.v) T1_5.l T2_8.r T3_8.r T4_7.l T5_4.l suffix1829 = some suffix1832 := by decide +kernel

private theorem ok_root_8_7_4_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_8.r.v).add T3_8.r.v).add T4_7.l.v).add T5_4.r.v) T1_5.l T2_8.r T3_8.r T4_7.l T5_4.r suffix1832 = some suffix1841 := by decide +kernel

private theorem ok_root_8_7_4_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_8.r.v).add T3_8.r.v).add T4_7.r.v).add T5_4.l.v) T1_5.l T2_8.r T3_8.r T4_7.r T5_4.l suffix1841 = some suffix1846 := by decide +kernel

private theorem ok_root_8_7_4_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_8.r.v).add T3_8.r.v).add T4_7.r.v).add T5_4.r.v) T1_5.l T2_8.r T3_8.r T4_7.r T5_4.r suffix1846 = some suffix1970 := by decide +kernel

private theorem ok_root_8_7_4_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_8.l.v).add T3_8.l.v).add T4_7.l.v).add T5_4.l.v) T1_5.r T2_8.l T3_8.l T4_7.l T5_4.l suffix1970 = some suffix1971 := by decide +kernel

private theorem ok_root_8_7_4_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_8.l.v).add T3_8.l.v).add T4_7.l.v).add T5_4.r.v) T1_5.r T2_8.l T3_8.l T4_7.l T5_4.r suffix1971 = some suffix1972 := by decide +kernel

private theorem ok_root_8_7_4_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_8.l.v).add T3_8.l.v).add T4_7.r.v).add T5_4.l.v) T1_5.r T2_8.l T3_8.l T4_7.r T5_4.l suffix1972 = some suffix1972 := by decide +kernel

private theorem ok_root_8_7_4_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_8.l.v).add T3_8.l.v).add T4_7.r.v).add T5_4.r.v) T1_5.r T2_8.l T3_8.l T4_7.r T5_4.r suffix1972 = some suffix1976 := by decide +kernel

private theorem ok_root_8_7_4_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_8.l.v).add T3_8.r.v).add T4_7.l.v).add T5_4.l.v) T1_5.r T2_8.l T3_8.r T4_7.l T5_4.l suffix1976 = some suffix1980 := by decide +kernel

private theorem ok_root_8_7_4_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_8.l.v).add T3_8.r.v).add T4_7.l.v).add T5_4.r.v) T1_5.r T2_8.l T3_8.r T4_7.l T5_4.r suffix1980 = some suffix1989 := by decide +kernel

private theorem ok_root_8_7_4_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_8.l.v).add T3_8.r.v).add T4_7.r.v).add T5_4.l.v) T1_5.r T2_8.l T3_8.r T4_7.r T5_4.l suffix1989 = some suffix1995 := by decide +kernel

private theorem ok_root_8_7_4_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_8.l.v).add T3_8.r.v).add T4_7.r.v).add T5_4.r.v) T1_5.r T2_8.l T3_8.r T4_7.r T5_4.r suffix1995 = some suffix2145 := by decide +kernel

private theorem ok_root_8_7_4_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_8.r.v).add T3_8.l.v).add T4_7.l.v).add T5_4.l.v) T1_5.r T2_8.r T3_8.l T4_7.l T5_4.l suffix2145 = some suffix2145 := by decide +kernel

private theorem ok_root_8_7_4_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_8.r.v).add T3_8.l.v).add T4_7.l.v).add T5_4.r.v) T1_5.r T2_8.r T3_8.l T4_7.l T5_4.r suffix2145 = some suffix2145 := by decide +kernel

private theorem ok_root_8_7_4_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_8.r.v).add T3_8.l.v).add T4_7.r.v).add T5_4.l.v) T1_5.r T2_8.r T3_8.l T4_7.r T5_4.l suffix2145 = some suffix2145 := by decide +kernel

private theorem ok_root_8_7_4_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_8.r.v).add T3_8.l.v).add T4_7.r.v).add T5_4.r.v) T1_5.r T2_8.r T3_8.l T4_7.r T5_4.r suffix2145 = some suffix2145 := by decide +kernel

private theorem ok_root_8_7_4_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_8.r.v).add T3_8.r.v).add T4_7.l.v).add T5_4.l.v) T1_5.r T2_8.r T3_8.r T4_7.l T5_4.l suffix2145 = some suffix2146 := by decide +kernel

private theorem ok_root_8_7_4_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_8.r.v).add T3_8.r.v).add T4_7.l.v).add T5_4.r.v) T1_5.r T2_8.r T3_8.r T4_7.l T5_4.r suffix2146 = some suffix2149 := by decide +kernel

private theorem ok_root_8_7_4_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_8.r.v).add T3_8.r.v).add T4_7.r.v).add T5_4.l.v) T1_5.r T2_8.r T3_8.r T4_7.r T5_4.l suffix2149 = some suffix2151 := by decide +kernel

private theorem ok_root_8_7_4_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_8.r.v).add T3_8.r.v).add T4_7.r.v).add T5_4.r.v) T1_5.r T2_8.r T3_8.r T4_7.r T5_4.r suffix2151 = some suffix2164 := by decide +kernel

private theorem ok_root_8_7_4 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_5.v).add T2_8.v).add T3_8.v).add T4_7.v).add T5_4.v) T1_5 T2_8 T3_8 T4_7 T5_4 suffix207 = some suffix2164 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_5 T2_8 T3_8 T4_7 T5_4 suffix208 = some suffix2164
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1970)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1826)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix321)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix276)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix228)
            · exact ok_root_8_7_4_b0
            · exact ok_root_8_7_4_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix278)
            · exact ok_root_8_7_4_b2
            · exact ok_root_8_7_4_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix785)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix443)
            · exact ok_root_8_7_4_b4
            · exact ok_root_8_7_4_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix927)
            · exact ok_root_8_7_4_b6
            · exact ok_root_8_7_4_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1829)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1828)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1827)
            · exact ok_root_8_7_4_b8
            · exact ok_root_8_7_4_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1828)
            · exact ok_root_8_7_4_b10
            · exact ok_root_8_7_4_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1841)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1832)
            · exact ok_root_8_7_4_b12
            · exact ok_root_8_7_4_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1846)
            · exact ok_root_8_7_4_b14
            · exact ok_root_8_7_4_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2145)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1976)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1972)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1971)
            · exact ok_root_8_7_4_b16
            · exact ok_root_8_7_4_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1972)
            · exact ok_root_8_7_4_b18
            · exact ok_root_8_7_4_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1989)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1980)
            · exact ok_root_8_7_4_b20
            · exact ok_root_8_7_4_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1995)
            · exact ok_root_8_7_4_b22
            · exact ok_root_8_7_4_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2145)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2145)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2145)
            · exact ok_root_8_7_4_b24
            · exact ok_root_8_7_4_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2145)
            · exact ok_root_8_7_4_b26
            · exact ok_root_8_7_4_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2149)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2146)
            · exact ok_root_8_7_4_b28
            · exact ok_root_8_7_4_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2151)
            · exact ok_root_8_7_4_b30
            · exact ok_root_8_7_4_b31

private theorem ok_root_8_7_5_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_8.l.v).add T3_8.l.v).add T4_7.l.v).add T5_5.l.v) T1_5.l T2_8.l T3_8.l T4_7.l T5_5.l suffix2165 = some suffix2166 := by decide +kernel

private theorem ok_root_8_7_5_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_8.l.v).add T3_8.l.v).add T4_7.l.v).add T5_5.r.v) T1_5.l T2_8.l T3_8.l T4_7.l T5_5.r suffix2166 = some suffix2166 := by decide +kernel

private theorem ok_root_8_7_5_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_8.l.v).add T3_8.l.v).add T4_7.r.v).add T5_5.l.v) T1_5.l T2_8.l T3_8.l T4_7.r T5_5.l suffix2166 = some suffix2178 := by decide +kernel

private theorem ok_root_8_7_5_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_8.l.v).add T3_8.l.v).add T4_7.r.v).add T5_5.r.v) T1_5.l T2_8.l T3_8.l T4_7.r T5_5.r suffix2178 = some suffix2179 := by decide +kernel

private theorem ok_root_8_7_5_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_8.l.v).add T3_8.r.v).add T4_7.l.v).add T5_5.l.v) T1_5.l T2_8.l T3_8.r T4_7.l T5_5.l suffix2179 = some suffix2191 := by decide +kernel

private theorem ok_root_8_7_5_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_8.l.v).add T3_8.r.v).add T4_7.l.v).add T5_5.r.v) T1_5.l T2_8.l T3_8.r T4_7.l T5_5.r suffix2191 = some suffix2192 := by decide +kernel

private theorem ok_root_8_7_5_b6_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.l.l.v).add T3_8.r.l.v).add T4_7.r.l.v).add T5_5.l.l.v) T1_5.l.l T2_8.l.l T3_8.r.l T4_7.r.l T5_5.l.l suffix2193 = some suffix2226 := by decide +kernel

private theorem ok_root_8_7_5_b6_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.l.l.v).add T3_8.r.l.v).add T4_7.r.l.v).add T5_5.l.r.v) T1_5.l.l T2_8.l.l T3_8.r.l T4_7.r.l T5_5.l.r suffix2226 = some suffix2227 := by decide +kernel

private theorem ok_root_8_7_5_b6_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.l.l.v).add T3_8.r.l.v).add T4_7.r.r.v).add T5_5.l.l.v) T1_5.l.l T2_8.l.l T3_8.r.l T4_7.r.r T5_5.l.l suffix2227 = some suffix2260 := by decide +kernel

private theorem ok_root_8_7_5_b6_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.l.l.v).add T3_8.r.l.v).add T4_7.r.r.v).add T5_5.l.r.v) T1_5.l.l T2_8.l.l T3_8.r.l T4_7.r.r T5_5.l.r suffix2260 = some suffix2261 := by decide +kernel

private theorem ok_root_8_7_5_b6_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.l.l.v).add T3_8.r.r.v).add T4_7.r.l.v).add T5_5.l.l.v) T1_5.l.l T2_8.l.l T3_8.r.r T4_7.r.l T5_5.l.l suffix2261 = some suffix2294 := by decide +kernel

private theorem ok_root_8_7_5_b6_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.l.l.v).add T3_8.r.r.v).add T4_7.r.l.v).add T5_5.l.r.v) T1_5.l.l T2_8.l.l T3_8.r.r T4_7.r.l T5_5.l.r suffix2294 = some suffix2295 := by decide +kernel

private theorem ok_root_8_7_5_b6_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.l.l.v).add T3_8.r.r.v).add T4_7.r.r.v).add T5_5.l.l.v) T1_5.l.l T2_8.l.l T3_8.r.r T4_7.r.r T5_5.l.l suffix2295 = some suffix2328 := by decide +kernel

private theorem ok_root_8_7_5_b6_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.l.l.v).add T3_8.r.r.v).add T4_7.r.r.v).add T5_5.l.r.v) T1_5.l.l T2_8.l.l T3_8.r.r T4_7.r.r T5_5.l.r suffix2328 = some suffix2361 := by decide +kernel

private theorem ok_root_8_7_5_b6_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.l.r.v).add T3_8.r.l.v).add T4_7.r.l.v).add T5_5.l.l.v) T1_5.l.l T2_8.l.r T3_8.r.l T4_7.r.l T5_5.l.l suffix2361 = some suffix2362 := by decide +kernel

private theorem ok_root_8_7_5_b6_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.l.r.v).add T3_8.r.l.v).add T4_7.r.l.v).add T5_5.l.r.v) T1_5.l.l T2_8.l.r T3_8.r.l T4_7.r.l T5_5.l.r suffix2362 = some suffix2363 := by decide +kernel

private theorem ok_root_8_7_5_b6_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.l.r.v).add T3_8.r.l.v).add T4_7.r.r.v).add T5_5.l.l.v) T1_5.l.l T2_8.l.r T3_8.r.l T4_7.r.r T5_5.l.l suffix2363 = some suffix2364 := by decide +kernel

private theorem ok_root_8_7_5_b6_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.l.r.v).add T3_8.r.l.v).add T4_7.r.r.v).add T5_5.l.r.v) T1_5.l.l T2_8.l.r T3_8.r.l T4_7.r.r T5_5.l.r suffix2364 = some suffix2365 := by decide +kernel

private theorem ok_root_8_7_5_b6_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.l.r.v).add T3_8.r.r.v).add T4_7.r.l.v).add T5_5.l.l.v) T1_5.l.l T2_8.l.r T3_8.r.r T4_7.r.l T5_5.l.l suffix2365 = some suffix2366 := by decide +kernel

private theorem ok_root_8_7_5_b6_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.l.r.v).add T3_8.r.r.v).add T4_7.r.l.v).add T5_5.l.r.v) T1_5.l.l T2_8.l.r T3_8.r.r T4_7.r.l T5_5.l.r suffix2366 = some suffix2367 := by decide +kernel

private theorem ok_root_8_7_5_b6_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.l.r.v).add T3_8.r.r.v).add T4_7.r.r.v).add T5_5.l.l.v) T1_5.l.l T2_8.l.r T3_8.r.r T4_7.r.r T5_5.l.l suffix2367 = some suffix2400 := by decide +kernel

private theorem ok_root_8_7_5_b6_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.l.r.v).add T3_8.r.r.v).add T4_7.r.r.v).add T5_5.l.r.v) T1_5.l.l T2_8.l.r T3_8.r.r T4_7.r.r T5_5.l.r suffix2400 = some suffix2401 := by decide +kernel

private theorem ok_root_8_7_5_b6_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.l.l.v).add T3_8.r.l.v).add T4_7.r.l.v).add T5_5.l.l.v) T1_5.l.r T2_8.l.l T3_8.r.l T4_7.r.l T5_5.l.l suffix2401 = some suffix2402 := by decide +kernel

private theorem ok_root_8_7_5_b6_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.l.l.v).add T3_8.r.l.v).add T4_7.r.l.v).add T5_5.l.r.v) T1_5.l.r T2_8.l.l T3_8.r.l T4_7.r.l T5_5.l.r suffix2402 = some suffix2403 := by decide +kernel

private theorem ok_root_8_7_5_b6_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.l.l.v).add T3_8.r.l.v).add T4_7.r.r.v).add T5_5.l.l.v) T1_5.l.r T2_8.l.l T3_8.r.l T4_7.r.r T5_5.l.l suffix2403 = some suffix2434 := by decide +kernel

private theorem ok_root_8_7_5_b6_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.l.l.v).add T3_8.r.l.v).add T4_7.r.r.v).add T5_5.l.r.v) T1_5.l.r T2_8.l.l T3_8.r.l T4_7.r.r T5_5.l.r suffix2434 = some suffix2435 := by decide +kernel

private theorem ok_root_8_7_5_b6_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.l.l.v).add T3_8.r.r.v).add T4_7.r.l.v).add T5_5.l.l.v) T1_5.l.r T2_8.l.l T3_8.r.r T4_7.r.l T5_5.l.l suffix2435 = some suffix2467 := by decide +kernel

private theorem ok_root_8_7_5_b6_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.l.l.v).add T3_8.r.r.v).add T4_7.r.l.v).add T5_5.l.r.v) T1_5.l.r T2_8.l.l T3_8.r.r T4_7.r.l T5_5.l.r suffix2467 = some suffix2468 := by decide +kernel

private theorem ok_root_8_7_5_b6_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.l.l.v).add T3_8.r.r.v).add T4_7.r.r.v).add T5_5.l.l.v) T1_5.l.r T2_8.l.l T3_8.r.r T4_7.r.r T5_5.l.l suffix2468 = some suffix2501 := by decide +kernel

private theorem ok_root_8_7_5_b6_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.l.l.v).add T3_8.r.r.v).add T4_7.r.r.v).add T5_5.l.r.v) T1_5.l.r T2_8.l.l T3_8.r.r T4_7.r.r T5_5.l.r suffix2501 = some suffix2502 := by decide +kernel

private theorem ok_root_8_7_5_b6_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.l.r.v).add T3_8.r.l.v).add T4_7.r.l.v).add T5_5.l.l.v) T1_5.l.r T2_8.l.r T3_8.r.l T4_7.r.l T5_5.l.l suffix2502 = some suffix2503 := by decide +kernel

private theorem ok_root_8_7_5_b6_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.l.r.v).add T3_8.r.l.v).add T4_7.r.l.v).add T5_5.l.r.v) T1_5.l.r T2_8.l.r T3_8.r.l T4_7.r.l T5_5.l.r suffix2503 = some suffix2504 := by decide +kernel

private theorem ok_root_8_7_5_b6_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.l.r.v).add T3_8.r.l.v).add T4_7.r.r.v).add T5_5.l.l.v) T1_5.l.r T2_8.l.r T3_8.r.l T4_7.r.r T5_5.l.l suffix2504 = some suffix2505 := by decide +kernel

private theorem ok_root_8_7_5_b6_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.l.r.v).add T3_8.r.l.v).add T4_7.r.r.v).add T5_5.l.r.v) T1_5.l.r T2_8.l.r T3_8.r.l T4_7.r.r T5_5.l.r suffix2505 = some suffix2506 := by decide +kernel

private theorem ok_root_8_7_5_b6_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.l.r.v).add T3_8.r.r.v).add T4_7.r.l.v).add T5_5.l.l.v) T1_5.l.r T2_8.l.r T3_8.r.r T4_7.r.l T5_5.l.l suffix2506 = some suffix2531 := by decide +kernel

private theorem ok_root_8_7_5_b6_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.l.r.v).add T3_8.r.r.v).add T4_7.r.l.v).add T5_5.l.r.v) T1_5.l.r T2_8.l.r T3_8.r.r T4_7.r.l T5_5.l.r suffix2531 = some suffix2532 := by decide +kernel

private theorem ok_root_8_7_5_b6_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.l.r.v).add T3_8.r.r.v).add T4_7.r.r.v).add T5_5.l.l.v) T1_5.l.r T2_8.l.r T3_8.r.r T4_7.r.r T5_5.l.l suffix2532 = some suffix2565 := by decide +kernel

private theorem ok_root_8_7_5_b6_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.l.r.v).add T3_8.r.r.v).add T4_7.r.r.v).add T5_5.l.r.v) T1_5.l.r T2_8.l.r T3_8.r.r T4_7.r.r T5_5.l.r suffix2565 = some suffix2566 := by decide +kernel

private theorem ok_root_8_7_5_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_8.l.v).add T3_8.r.v).add T4_7.r.v).add T5_5.l.v) T1_5.l T2_8.l T3_8.r T4_7.r T5_5.l suffix2192 = some suffix2566 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_5.l T2_8.l T3_8.r T4_7.r T5_5.l suffix2193 = some suffix2566
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2401)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2361)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2261)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2227)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2226)
            · exact ok_root_8_7_5_b6_b0
            · exact ok_root_8_7_5_b6_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2260)
            · exact ok_root_8_7_5_b6_b2
            · exact ok_root_8_7_5_b6_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2295)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2294)
            · exact ok_root_8_7_5_b6_b4
            · exact ok_root_8_7_5_b6_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2328)
            · exact ok_root_8_7_5_b6_b6
            · exact ok_root_8_7_5_b6_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2365)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2363)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2362)
            · exact ok_root_8_7_5_b6_b8
            · exact ok_root_8_7_5_b6_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2364)
            · exact ok_root_8_7_5_b6_b10
            · exact ok_root_8_7_5_b6_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2367)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2366)
            · exact ok_root_8_7_5_b6_b12
            · exact ok_root_8_7_5_b6_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2400)
            · exact ok_root_8_7_5_b6_b14
            · exact ok_root_8_7_5_b6_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2502)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2435)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2403)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2402)
            · exact ok_root_8_7_5_b6_b16
            · exact ok_root_8_7_5_b6_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2434)
            · exact ok_root_8_7_5_b6_b18
            · exact ok_root_8_7_5_b6_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2468)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2467)
            · exact ok_root_8_7_5_b6_b20
            · exact ok_root_8_7_5_b6_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2501)
            · exact ok_root_8_7_5_b6_b22
            · exact ok_root_8_7_5_b6_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2506)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2504)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2503)
            · exact ok_root_8_7_5_b6_b24
            · exact ok_root_8_7_5_b6_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2505)
            · exact ok_root_8_7_5_b6_b26
            · exact ok_root_8_7_5_b6_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2532)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2531)
            · exact ok_root_8_7_5_b6_b28
            · exact ok_root_8_7_5_b6_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2565)
            · exact ok_root_8_7_5_b6_b30
            · exact ok_root_8_7_5_b6_b31

private theorem ok_root_8_7_5_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_8.l.v).add T3_8.r.v).add T4_7.r.v).add T5_5.r.v) T1_5.l T2_8.l T3_8.r T4_7.r T5_5.r suffix2566 = some suffix2574 := by decide +kernel

private theorem ok_root_8_7_5_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_8.r.v).add T3_8.l.v).add T4_7.l.v).add T5_5.l.v) T1_5.l T2_8.r T3_8.l T4_7.l T5_5.l suffix2574 = some suffix2574 := by decide +kernel

private theorem ok_root_8_7_5_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_8.r.v).add T3_8.l.v).add T4_7.l.v).add T5_5.r.v) T1_5.l T2_8.r T3_8.l T4_7.l T5_5.r suffix2574 = some suffix2574 := by decide +kernel

private theorem ok_root_8_7_5_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_8.r.v).add T3_8.l.v).add T4_7.r.v).add T5_5.l.v) T1_5.l T2_8.r T3_8.l T4_7.r T5_5.l suffix2574 = some suffix2575 := by decide +kernel

private theorem ok_root_8_7_5_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_8.r.v).add T3_8.l.v).add T4_7.r.v).add T5_5.r.v) T1_5.l T2_8.r T3_8.l T4_7.r T5_5.r suffix2575 = some suffix2575 := by decide +kernel

private theorem ok_root_8_7_5_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_8.r.v).add T3_8.r.v).add T4_7.l.v).add T5_5.l.v) T1_5.l T2_8.r T3_8.r T4_7.l T5_5.l suffix2575 = some suffix2576 := by decide +kernel

private theorem ok_root_8_7_5_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_8.r.v).add T3_8.r.v).add T4_7.l.v).add T5_5.r.v) T1_5.l T2_8.r T3_8.r T4_7.l T5_5.r suffix2576 = some suffix2576 := by decide +kernel

private theorem ok_root_8_7_5_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_8.r.v).add T3_8.r.v).add T4_7.r.v).add T5_5.l.v) T1_5.l T2_8.r T3_8.r T4_7.r T5_5.l suffix2576 = some suffix2590 := by decide +kernel

private theorem ok_root_8_7_5_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_8.r.v).add T3_8.r.v).add T4_7.r.v).add T5_5.r.v) T1_5.l T2_8.r T3_8.r T4_7.r T5_5.r suffix2590 = some suffix2591 := by decide +kernel

private theorem ok_root_8_7_5_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_8.l.v).add T3_8.l.v).add T4_7.l.v).add T5_5.l.v) T1_5.r T2_8.l T3_8.l T4_7.l T5_5.l suffix2591 = some suffix2592 := by decide +kernel

private theorem ok_root_8_7_5_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_8.l.v).add T3_8.l.v).add T4_7.l.v).add T5_5.r.v) T1_5.r T2_8.l T3_8.l T4_7.l T5_5.r suffix2592 = some suffix2592 := by decide +kernel

private theorem ok_root_8_7_5_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_8.l.v).add T3_8.l.v).add T4_7.r.v).add T5_5.l.v) T1_5.r T2_8.l T3_8.l T4_7.r T5_5.l suffix2592 = some suffix2593 := by decide +kernel

private theorem ok_root_8_7_5_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_8.l.v).add T3_8.l.v).add T4_7.r.v).add T5_5.r.v) T1_5.r T2_8.l T3_8.l T4_7.r T5_5.r suffix2593 = some suffix2593 := by decide +kernel

private theorem ok_root_8_7_5_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_8.l.v).add T3_8.r.v).add T4_7.l.v).add T5_5.l.v) T1_5.r T2_8.l T3_8.r T4_7.l T5_5.l suffix2593 = some suffix2594 := by decide +kernel

private theorem ok_root_8_7_5_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_8.l.v).add T3_8.r.v).add T4_7.l.v).add T5_5.r.v) T1_5.r T2_8.l T3_8.r T4_7.l T5_5.r suffix2594 = some suffix2594 := by decide +kernel

private theorem ok_root_8_7_5_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_8.l.v).add T3_8.r.v).add T4_7.r.v).add T5_5.l.v) T1_5.r T2_8.l T3_8.r T4_7.r T5_5.l suffix2594 = some suffix2610 := by decide +kernel

private theorem ok_root_8_7_5_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_8.l.v).add T3_8.r.v).add T4_7.r.v).add T5_5.r.v) T1_5.r T2_8.l T3_8.r T4_7.r T5_5.r suffix2610 = some suffix2611 := by decide +kernel

private theorem ok_root_8_7_5_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_8.r.v).add T3_8.l.v).add T4_7.l.v).add T5_5.l.v) T1_5.r T2_8.r T3_8.l T4_7.l T5_5.l suffix2611 = some suffix2611 := by decide +kernel

private theorem ok_root_8_7_5_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_8.r.v).add T3_8.l.v).add T4_7.l.v).add T5_5.r.v) T1_5.r T2_8.r T3_8.l T4_7.l T5_5.r suffix2611 = some suffix2611 := by decide +kernel

private theorem ok_root_8_7_5_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_8.r.v).add T3_8.l.v).add T4_7.r.v).add T5_5.l.v) T1_5.r T2_8.r T3_8.l T4_7.r T5_5.l suffix2611 = some suffix2611 := by decide +kernel

private theorem ok_root_8_7_5_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_8.r.v).add T3_8.l.v).add T4_7.r.v).add T5_5.r.v) T1_5.r T2_8.r T3_8.l T4_7.r T5_5.r suffix2611 = some suffix2611 := by decide +kernel

private theorem ok_root_8_7_5_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_8.r.v).add T3_8.r.v).add T4_7.l.v).add T5_5.l.v) T1_5.r T2_8.r T3_8.r T4_7.l T5_5.l suffix2611 = some suffix2612 := by decide +kernel

private theorem ok_root_8_7_5_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_8.r.v).add T3_8.r.v).add T4_7.l.v).add T5_5.r.v) T1_5.r T2_8.r T3_8.r T4_7.l T5_5.r suffix2612 = some suffix2612 := by decide +kernel

private theorem ok_root_8_7_5_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_8.r.v).add T3_8.r.v).add T4_7.r.v).add T5_5.l.v) T1_5.r T2_8.r T3_8.r T4_7.r T5_5.l suffix2612 = some suffix2616 := by decide +kernel

private theorem ok_root_8_7_5_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_8.r.v).add T3_8.r.v).add T4_7.r.v).add T5_5.r.v) T1_5.r T2_8.r T3_8.r T4_7.r T5_5.r suffix2616 = some suffix2617 := by decide +kernel

private theorem ok_root_8_7_5 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_5.v).add T2_8.v).add T3_8.v).add T4_7.v).add T5_5.v) T1_5 T2_8 T3_8 T4_7 T5_5 suffix2164 = some suffix2617 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_5 T2_8 T3_8 T4_7 T5_5 suffix2165 = some suffix2617
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2591)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2574)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2179)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2166)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2166)
            · exact ok_root_8_7_5_b0
            · exact ok_root_8_7_5_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2178)
            · exact ok_root_8_7_5_b2
            · exact ok_root_8_7_5_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2192)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2191)
            · exact ok_root_8_7_5_b4
            · exact ok_root_8_7_5_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2566)
            · exact ok_root_8_7_5_b6
            · exact ok_root_8_7_5_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2575)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2574)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2574)
            · exact ok_root_8_7_5_b8
            · exact ok_root_8_7_5_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2575)
            · exact ok_root_8_7_5_b10
            · exact ok_root_8_7_5_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2576)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2576)
            · exact ok_root_8_7_5_b12
            · exact ok_root_8_7_5_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2590)
            · exact ok_root_8_7_5_b14
            · exact ok_root_8_7_5_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2611)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2593)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2592)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2592)
            · exact ok_root_8_7_5_b16
            · exact ok_root_8_7_5_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2593)
            · exact ok_root_8_7_5_b18
            · exact ok_root_8_7_5_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2594)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2594)
            · exact ok_root_8_7_5_b20
            · exact ok_root_8_7_5_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2610)
            · exact ok_root_8_7_5_b22
            · exact ok_root_8_7_5_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2611)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2611)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2611)
            · exact ok_root_8_7_5_b24
            · exact ok_root_8_7_5_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2611)
            · exact ok_root_8_7_5_b26
            · exact ok_root_8_7_5_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2612)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2612)
            · exact ok_root_8_7_5_b28
            · exact ok_root_8_7_5_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2616)
            · exact ok_root_8_7_5_b30
            · exact ok_root_8_7_5_b31

private theorem ok_root_8_7_6 : run_root_8_7 T5_6 suffix2617 = some suffix2618 := by decide +kernel

private theorem ok_root_8_7_7 : run_root_8_7 T5_7 suffix2618 = some suffix2618 := by decide +kernel

private theorem ok_root_8_7_8 : run_root_8_7 T5_8 suffix2618 = some suffix2618 := by decide +kernel

private theorem ok_root_8_7_9 : run_root_8_7 T5_9 suffix2618 = some suffix2618 := by decide +kernel

private theorem ok_root_8_7_10 : run_root_8_7 T5_10 suffix2618 = some suffix2618 := by decide +kernel

private theorem ok_root_8_7_11 : run_root_8_7 T5_11 suffix2618 = some suffix2618 := by decide +kernel

private theorem ok_root_8_7 : run_root_8 T4_7 suffix198 = some suffix2618 := by
  have h12 : allH [] run_root_8_7 suffix2618 = some suffix2618 := rfl
  have h11 := prepend (f := run_root_8_7) ok_root_8_7_11 h12
  have h10 := prepend (f := run_root_8_7) ok_root_8_7_10 h11
  have h9 := prepend (f := run_root_8_7) ok_root_8_7_9 h10
  have h8 := prepend (f := run_root_8_7) ok_root_8_7_8 h9
  have h7 := prepend (f := run_root_8_7) ok_root_8_7_7 h8
  have h6 := prepend (f := run_root_8_7) ok_root_8_7_6 h7
  have h5 := prepend (f := run_root_8_7) ok_root_8_7_5 h6
  have h4 := prepend (f := run_root_8_7) ok_root_8_7_4 h5
  have h3 := prepend (f := run_root_8_7) ok_root_8_7_3 h4
  have h2 := prepend (f := run_root_8_7) ok_root_8_7_2 h3
  have h1 := prepend (f := run_root_8_7) ok_root_8_7_1 h2
  have h0 := prepend (f := run_root_8_7) ok_root_8_7_0 h1
  exact h0

private noncomputable def run_root_8_8 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_5.v).add T2_8.v).add T3_8.v).add T4_8.v).add v.v) T1_5 T2_8 T3_8 T4_8 v

private theorem ok_root_8_8_0 : run_root_8_8 T5_0 suffix2618 = some suffix2618 := by decide +kernel

private theorem ok_root_8_8_1 : run_root_8_8 T5_1 suffix2618 = some suffix2618 := by decide +kernel

private theorem ok_root_8_8_2 : run_root_8_8 T5_2 suffix2618 = some suffix2618 := by decide +kernel

private theorem ok_root_8_8_3 : run_root_8_8 T5_3 suffix2618 = some suffix2619 := by decide +kernel

private theorem ok_root_8_8_4 : run_root_8_8 T5_4 suffix2619 = some suffix2803 := by decide +kernel

private theorem ok_root_8_8_5_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_8.l.v).add T3_8.l.v).add T4_8.l.v).add T5_5.l.v) T1_5.l T2_8.l T3_8.l T4_8.l T5_5.l suffix2804 = some suffix2805 := by decide +kernel

private theorem ok_root_8_8_5_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_8.l.v).add T3_8.l.v).add T4_8.l.v).add T5_5.r.v) T1_5.l T2_8.l T3_8.l T4_8.l T5_5.r suffix2805 = some suffix2806 := by decide +kernel

private theorem ok_root_8_8_5_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_8.l.v).add T3_8.l.v).add T4_8.r.v).add T5_5.l.v) T1_5.l T2_8.l T3_8.l T4_8.r T5_5.l suffix2806 = some suffix2806 := by decide +kernel

private theorem ok_root_8_8_5_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_8.l.v).add T3_8.l.v).add T4_8.r.v).add T5_5.r.v) T1_5.l T2_8.l T3_8.l T4_8.r T5_5.r suffix2806 = some suffix2806 := by decide +kernel

private theorem ok_root_8_8_5_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_8.l.v).add T3_8.r.v).add T4_8.l.v).add T5_5.l.v) T1_5.l T2_8.l T3_8.r T4_8.l T5_5.l suffix2806 = some suffix3062 := by decide +kernel

private theorem ok_root_8_8_5_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_8.l.v).add T3_8.r.v).add T4_8.l.v).add T5_5.r.v) T1_5.l T2_8.l T3_8.r T4_8.l T5_5.r suffix3062 = some suffix3076 := by decide +kernel

private theorem ok_root_8_8_5_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_8.l.v).add T3_8.r.v).add T4_8.r.v).add T5_5.l.v) T1_5.l T2_8.l T3_8.r T4_8.r T5_5.l suffix3076 = some suffix3086 := by decide +kernel

private theorem ok_root_8_8_5_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_8.l.v).add T3_8.r.v).add T4_8.r.v).add T5_5.r.v) T1_5.l T2_8.l T3_8.r T4_8.r T5_5.r suffix3086 = some suffix3091 := by decide +kernel

private theorem ok_root_8_8_5_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_8.r.v).add T3_8.l.v).add T4_8.l.v).add T5_5.l.v) T1_5.l T2_8.r T3_8.l T4_8.l T5_5.l suffix3091 = some suffix3091 := by decide +kernel

private theorem ok_root_8_8_5_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_8.r.v).add T3_8.l.v).add T4_8.l.v).add T5_5.r.v) T1_5.l T2_8.r T3_8.l T4_8.l T5_5.r suffix3091 = some suffix3091 := by decide +kernel

private theorem ok_root_8_8_5_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_8.r.v).add T3_8.l.v).add T4_8.r.v).add T5_5.l.v) T1_5.l T2_8.r T3_8.l T4_8.r T5_5.l suffix3091 = some suffix3091 := by decide +kernel

private theorem ok_root_8_8_5_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_8.r.v).add T3_8.l.v).add T4_8.r.v).add T5_5.r.v) T1_5.l T2_8.r T3_8.l T4_8.r T5_5.r suffix3091 = some suffix3091 := by decide +kernel

private theorem ok_root_8_8_5_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_8.r.v).add T3_8.r.v).add T4_8.l.v).add T5_5.l.v) T1_5.l T2_8.r T3_8.r T4_8.l T5_5.l suffix3091 = some suffix3101 := by decide +kernel

private theorem ok_root_8_8_5_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_8.r.v).add T3_8.r.v).add T4_8.l.v).add T5_5.r.v) T1_5.l T2_8.r T3_8.r T4_8.l T5_5.r suffix3101 = some suffix3102 := by decide +kernel

private theorem ok_root_8_8_5_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_8.r.v).add T3_8.r.v).add T4_8.r.v).add T5_5.l.v) T1_5.l T2_8.r T3_8.r T4_8.r T5_5.l suffix3102 = some suffix3103 := by decide +kernel

private theorem ok_root_8_8_5_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_8.r.v).add T3_8.r.v).add T4_8.r.v).add T5_5.r.v) T1_5.l T2_8.r T3_8.r T4_8.r T5_5.r suffix3103 = some suffix3104 := by decide +kernel

private theorem ok_root_8_8_5_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_8.l.v).add T3_8.l.v).add T4_8.l.v).add T5_5.l.v) T1_5.r T2_8.l T3_8.l T4_8.l T5_5.l suffix3104 = some suffix3105 := by decide +kernel

private theorem ok_root_8_8_5_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_8.l.v).add T3_8.l.v).add T4_8.l.v).add T5_5.r.v) T1_5.r T2_8.l T3_8.l T4_8.l T5_5.r suffix3105 = some suffix3105 := by decide +kernel

private theorem ok_root_8_8_5_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_8.l.v).add T3_8.l.v).add T4_8.r.v).add T5_5.l.v) T1_5.r T2_8.l T3_8.l T4_8.r T5_5.l suffix3105 = some suffix3105 := by decide +kernel

private theorem ok_root_8_8_5_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_8.l.v).add T3_8.l.v).add T4_8.r.v).add T5_5.r.v) T1_5.r T2_8.l T3_8.l T4_8.r T5_5.r suffix3105 = some suffix3105 := by decide +kernel

private theorem ok_root_8_8_5_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_8.l.v).add T3_8.r.v).add T4_8.l.v).add T5_5.l.v) T1_5.r T2_8.l T3_8.r T4_8.l T5_5.l suffix3105 = some suffix3119 := by decide +kernel

private theorem ok_root_8_8_5_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_8.l.v).add T3_8.r.v).add T4_8.l.v).add T5_5.r.v) T1_5.r T2_8.l T3_8.r T4_8.l T5_5.r suffix3119 = some suffix3120 := by decide +kernel

private theorem ok_root_8_8_5_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_8.l.v).add T3_8.r.v).add T4_8.r.v).add T5_5.l.v) T1_5.r T2_8.l T3_8.r T4_8.r T5_5.l suffix3120 = some suffix3121 := by decide +kernel

private theorem ok_root_8_8_5_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_8.l.v).add T3_8.r.v).add T4_8.r.v).add T5_5.r.v) T1_5.r T2_8.l T3_8.r T4_8.r T5_5.r suffix3121 = some suffix3122 := by decide +kernel

private theorem ok_root_8_8_5_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_8.r.v).add T3_8.l.v).add T4_8.l.v).add T5_5.l.v) T1_5.r T2_8.r T3_8.l T4_8.l T5_5.l suffix3122 = some suffix3122 := by decide +kernel

private theorem ok_root_8_8_5_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_8.r.v).add T3_8.l.v).add T4_8.l.v).add T5_5.r.v) T1_5.r T2_8.r T3_8.l T4_8.l T5_5.r suffix3122 = some suffix3122 := by decide +kernel

private theorem ok_root_8_8_5_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_8.r.v).add T3_8.l.v).add T4_8.r.v).add T5_5.l.v) T1_5.r T2_8.r T3_8.l T4_8.r T5_5.l suffix3122 = some suffix3122 := by decide +kernel

private theorem ok_root_8_8_5_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_8.r.v).add T3_8.l.v).add T4_8.r.v).add T5_5.r.v) T1_5.r T2_8.r T3_8.l T4_8.r T5_5.r suffix3122 = some suffix3122 := by decide +kernel

private theorem ok_root_8_8_5_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_8.r.v).add T3_8.r.v).add T4_8.l.v).add T5_5.l.v) T1_5.r T2_8.r T3_8.r T4_8.l T5_5.l suffix3122 = some suffix3127 := by decide +kernel

private theorem ok_root_8_8_5_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_8.r.v).add T3_8.r.v).add T4_8.l.v).add T5_5.r.v) T1_5.r T2_8.r T3_8.r T4_8.l T5_5.r suffix3127 = some suffix3128 := by decide +kernel

private theorem ok_root_8_8_5_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_8.r.v).add T3_8.r.v).add T4_8.r.v).add T5_5.l.v) T1_5.r T2_8.r T3_8.r T4_8.r T5_5.l suffix3128 = some suffix3129 := by decide +kernel

private theorem ok_root_8_8_5_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_8.r.v).add T3_8.r.v).add T4_8.r.v).add T5_5.r.v) T1_5.r T2_8.r T3_8.r T4_8.r T5_5.r suffix3129 = some suffix3129 := by decide +kernel

private theorem ok_root_8_8_5 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_5.v).add T2_8.v).add T3_8.v).add T4_8.v).add T5_5.v) T1_5 T2_8 T3_8 T4_8 T5_5 suffix2803 = some suffix3129 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_5 T2_8 T3_8 T4_8 T5_5 suffix2804 = some suffix3129
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3104)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3091)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2806)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2806)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2805)
            · exact ok_root_8_8_5_b0
            · exact ok_root_8_8_5_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2806)
            · exact ok_root_8_8_5_b2
            · exact ok_root_8_8_5_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3076)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3062)
            · exact ok_root_8_8_5_b4
            · exact ok_root_8_8_5_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3086)
            · exact ok_root_8_8_5_b6
            · exact ok_root_8_8_5_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3091)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3091)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3091)
            · exact ok_root_8_8_5_b8
            · exact ok_root_8_8_5_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3091)
            · exact ok_root_8_8_5_b10
            · exact ok_root_8_8_5_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3102)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3101)
            · exact ok_root_8_8_5_b12
            · exact ok_root_8_8_5_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3103)
            · exact ok_root_8_8_5_b14
            · exact ok_root_8_8_5_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3122)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3105)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3105)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3105)
            · exact ok_root_8_8_5_b16
            · exact ok_root_8_8_5_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3105)
            · exact ok_root_8_8_5_b18
            · exact ok_root_8_8_5_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3120)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3119)
            · exact ok_root_8_8_5_b20
            · exact ok_root_8_8_5_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3121)
            · exact ok_root_8_8_5_b22
            · exact ok_root_8_8_5_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3122)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3122)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3122)
            · exact ok_root_8_8_5_b24
            · exact ok_root_8_8_5_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3122)
            · exact ok_root_8_8_5_b26
            · exact ok_root_8_8_5_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3128)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3127)
            · exact ok_root_8_8_5_b28
            · exact ok_root_8_8_5_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3129)
            · exact ok_root_8_8_5_b30
            · exact ok_root_8_8_5_b31

private theorem ok_root_8_8_6 : run_root_8_8 T5_6 suffix3129 = some suffix3131 := by decide +kernel

private theorem ok_root_8_8_7 : run_root_8_8 T5_7 suffix3131 = some suffix3131 := by decide +kernel

private theorem ok_root_8_8_8 : run_root_8_8 T5_8 suffix3131 = some suffix3131 := by decide +kernel

private theorem ok_root_8_8_9 : run_root_8_8 T5_9 suffix3131 = some suffix3131 := by decide +kernel

private theorem ok_root_8_8_10 : run_root_8_8 T5_10 suffix3131 = some suffix3131 := by decide +kernel

private theorem ok_root_8_8_11 : run_root_8_8 T5_11 suffix3131 = some suffix3131 := by decide +kernel

private theorem ok_root_8_8 : run_root_8 T4_8 suffix2618 = some suffix3131 := by
  have h12 : allH [] run_root_8_8 suffix3131 = some suffix3131 := rfl
  have h11 := prepend (f := run_root_8_8) ok_root_8_8_11 h12
  have h10 := prepend (f := run_root_8_8) ok_root_8_8_10 h11
  have h9 := prepend (f := run_root_8_8) ok_root_8_8_9 h10
  have h8 := prepend (f := run_root_8_8) ok_root_8_8_8 h9
  have h7 := prepend (f := run_root_8_8) ok_root_8_8_7 h8
  have h6 := prepend (f := run_root_8_8) ok_root_8_8_6 h7
  have h5 := prepend (f := run_root_8_8) ok_root_8_8_5 h6
  have h4 := prepend (f := run_root_8_8) ok_root_8_8_4 h5
  have h3 := prepend (f := run_root_8_8) ok_root_8_8_3 h4
  have h2 := prepend (f := run_root_8_8) ok_root_8_8_2 h3
  have h1 := prepend (f := run_root_8_8) ok_root_8_8_1 h2
  have h0 := prepend (f := run_root_8_8) ok_root_8_8_0 h1
  exact h0

private theorem ok_root_8_9 : run_root_8 T4_9 suffix3131 = some suffix3133 := by decide +kernel

private theorem ok_root_8_10 : run_root_8 T4_10 suffix3133 = some suffix3133 := by decide +kernel

private theorem ok_root_8_11 : run_root_8 T4_11 suffix3133 = some suffix3133 := by decide +kernel

private theorem ok_root_8 : run_root T3_8 suffix146 = some suffix3133 := by
  have h12 : allH [] run_root_8 suffix3133 = some suffix3133 := rfl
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
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_5.v).add T2_8.v).add T3_9.v).add v.v) T1_5 T2_8 T3_9 v L5

private theorem ok_root_9_0 : run_root_9 T4_0 suffix3133 = some suffix3133 := by decide +kernel

private theorem ok_root_9_1 : run_root_9 T4_1 suffix3133 = some suffix3135 := by decide +kernel

private theorem ok_root_9_2 : run_root_9 T4_2 suffix3135 = some suffix3135 := by decide +kernel

private theorem ok_root_9_3 : run_root_9 T4_3 suffix3135 = some suffix3135 := by decide +kernel

private theorem ok_root_9_4 : run_root_9 T4_4 suffix3135 = some suffix3135 := by decide +kernel

private theorem ok_root_9_5 : run_root_9 T4_5 suffix3135 = some suffix3135 := by decide +kernel

private theorem ok_root_9_6 : run_root_9 T4_6 suffix3135 = some suffix3139 := by decide +kernel

private noncomputable def run_root_9_7 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_5.v).add T2_8.v).add T3_9.v).add T4_7.v).add v.v) T1_5 T2_8 T3_9 T4_7 v

private theorem ok_root_9_7_0 : run_root_9_7 T5_0 suffix3139 = some suffix3139 := by decide +kernel

private theorem ok_root_9_7_1 : run_root_9_7 T5_1 suffix3139 = some suffix3140 := by decide +kernel

private theorem ok_root_9_7_2 : run_root_9_7 T5_2 suffix3140 = some suffix3141 := by decide +kernel

private theorem ok_root_9_7_3 : run_root_9_7 T5_3 suffix3141 = some suffix3145 := by decide +kernel

private theorem ok_root_9_7_4_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_8.l.v).add T3_9.l.v).add T4_7.l.v).add T5_4.l.v) T1_5.l T2_8.l T3_9.l T4_7.l T5_4.l suffix3146 = some suffix3157 := by decide +kernel

private theorem ok_root_9_7_4_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_8.l.v).add T3_9.l.v).add T4_7.l.v).add T5_4.r.v) T1_5.l T2_8.l T3_9.l T4_7.l T5_4.r suffix3157 = some suffix3184 := by decide +kernel

private theorem ok_root_9_7_4_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_8.l.v).add T3_9.l.v).add T4_7.r.v).add T5_4.l.v) T1_5.l T2_8.l T3_9.l T4_7.r T5_4.l suffix3184 = some suffix3219 := by decide +kernel

private theorem ok_root_9_7_4_b3_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.l.l.v).add T3_9.l.l.v).add T4_7.r.l.v).add T5_4.r.l.v) T1_5.l.l T2_8.l.l T3_9.l.l T4_7.r.l T5_4.r.l suffix3220 = some suffix3253 := by decide +kernel

private theorem ok_root_9_7_4_b3_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.l.l.v).add T3_9.l.l.v).add T4_7.r.l.v).add T5_4.r.r.v) T1_5.l.l T2_8.l.l T3_9.l.l T4_7.r.l T5_4.r.r suffix3253 = some suffix3286 := by decide +kernel

private theorem ok_root_9_7_4_b3_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.l.l.v).add T3_9.l.l.v).add T4_7.r.r.v).add T5_4.r.l.v) T1_5.l.l T2_8.l.l T3_9.l.l T4_7.r.r T5_4.r.l suffix3286 = some suffix3319 := by decide +kernel

private theorem ok_root_9_7_4_b3_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.l.l.v).add T3_9.l.l.v).add T4_7.r.r.v).add T5_4.r.r.v) T1_5.l.l T2_8.l.l T3_9.l.l T4_7.r.r T5_4.r.r suffix3319 = some suffix3352 := by decide +kernel

private theorem ok_root_9_7_4_b3_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.l.l.v).add T3_9.l.r.v).add T4_7.r.l.v).add T5_4.r.l.v) T1_5.l.l T2_8.l.l T3_9.l.r T4_7.r.l T5_4.r.l suffix3352 = some suffix3353 := by decide +kernel

private theorem ok_root_9_7_4_b3_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.l.l.v).add T3_9.l.r.v).add T4_7.r.l.v).add T5_4.r.r.v) T1_5.l.l T2_8.l.l T3_9.l.r T4_7.r.l T5_4.r.r suffix3353 = some suffix3354 := by decide +kernel

private theorem ok_root_9_7_4_b3_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.l.l.v).add T3_9.l.r.v).add T4_7.r.r.v).add T5_4.r.l.v) T1_5.l.l T2_8.l.l T3_9.l.r T4_7.r.r T5_4.r.l suffix3354 = some suffix3387 := by decide +kernel

private theorem ok_root_9_7_4_b3_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.l.l.v).add T3_9.l.r.v).add T4_7.r.r.v).add T5_4.r.r.v) T1_5.l.l T2_8.l.l T3_9.l.r T4_7.r.r T5_4.r.r suffix3387 = some suffix3420 := by decide +kernel

private theorem ok_root_9_7_4_b3_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.l.r.v).add T3_9.l.l.v).add T4_7.r.l.v).add T5_4.r.l.v) T1_5.l.l T2_8.l.r T3_9.l.l T4_7.r.l T5_4.r.l suffix3420 = some suffix3453 := by decide +kernel

private theorem ok_root_9_7_4_b3_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.l.r.v).add T3_9.l.l.v).add T4_7.r.l.v).add T5_4.r.r.v) T1_5.l.l T2_8.l.r T3_9.l.l T4_7.r.l T5_4.r.r suffix3453 = some suffix3486 := by decide +kernel

private theorem ok_root_9_7_4_b3_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.l.r.v).add T3_9.l.l.v).add T4_7.r.r.v).add T5_4.r.l.v) T1_5.l.l T2_8.l.r T3_9.l.l T4_7.r.r T5_4.r.l suffix3486 = some suffix3519 := by decide +kernel

private theorem ok_root_9_7_4_b3_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.l.r.v).add T3_9.l.l.v).add T4_7.r.r.v).add T5_4.r.r.v) T1_5.l.l T2_8.l.r T3_9.l.l T4_7.r.r T5_4.r.r suffix3519 = some suffix3552 := by decide +kernel

private theorem ok_root_9_7_4_b3_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.l.r.v).add T3_9.l.r.v).add T4_7.r.l.v).add T5_4.r.l.v) T1_5.l.l T2_8.l.r T3_9.l.r T4_7.r.l T5_4.r.l suffix3552 = some suffix3575 := by decide +kernel

private theorem ok_root_9_7_4_b3_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.l.r.v).add T3_9.l.r.v).add T4_7.r.l.v).add T5_4.r.r.v) T1_5.l.l T2_8.l.r T3_9.l.r T4_7.r.l T5_4.r.r suffix3575 = some suffix3576 := by decide +kernel

private theorem ok_root_9_7_4_b3_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.l.r.v).add T3_9.l.r.v).add T4_7.r.r.v).add T5_4.r.l.v) T1_5.l.l T2_8.l.r T3_9.l.r T4_7.r.r T5_4.r.l suffix3576 = some suffix3609 := by decide +kernel

private theorem ok_root_9_7_4_b3_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.l.r.v).add T3_9.l.r.v).add T4_7.r.r.v).add T5_4.r.r.v) T1_5.l.l T2_8.l.r T3_9.l.r T4_7.r.r T5_4.r.r suffix3609 = some suffix3642 := by decide +kernel

private theorem ok_root_9_7_4_b3_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.l.l.v).add T3_9.l.l.v).add T4_7.r.l.v).add T5_4.r.l.v) T1_5.l.r T2_8.l.l T3_9.l.l T4_7.r.l T5_4.r.l suffix3642 = some suffix3674 := by decide +kernel

private theorem ok_root_9_7_4_b3_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.l.l.v).add T3_9.l.l.v).add T4_7.r.l.v).add T5_4.r.r.v) T1_5.l.r T2_8.l.l T3_9.l.l T4_7.r.l T5_4.r.r suffix3674 = some suffix3707 := by decide +kernel

private theorem ok_root_9_7_4_b3_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.l.l.v).add T3_9.l.l.v).add T4_7.r.r.v).add T5_4.r.l.v) T1_5.l.r T2_8.l.l T3_9.l.l T4_7.r.r T5_4.r.l suffix3707 = some suffix3740 := by decide +kernel

private theorem ok_root_9_7_4_b3_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.l.l.v).add T3_9.l.l.v).add T4_7.r.r.v).add T5_4.r.r.v) T1_5.l.r T2_8.l.l T3_9.l.l T4_7.r.r T5_4.r.r suffix3740 = some suffix3773 := by decide +kernel

private theorem ok_root_9_7_4_b3_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.l.l.v).add T3_9.l.r.v).add T4_7.r.l.v).add T5_4.r.l.v) T1_5.l.r T2_8.l.l T3_9.l.r T4_7.r.l T5_4.r.l suffix3773 = some suffix3774 := by decide +kernel

private theorem ok_root_9_7_4_b3_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.l.l.v).add T3_9.l.r.v).add T4_7.r.l.v).add T5_4.r.r.v) T1_5.l.r T2_8.l.l T3_9.l.r T4_7.r.l T5_4.r.r suffix3774 = some suffix3775 := by decide +kernel

private theorem ok_root_9_7_4_b3_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.l.l.v).add T3_9.l.r.v).add T4_7.r.r.v).add T5_4.r.l.v) T1_5.l.r T2_8.l.l T3_9.l.r T4_7.r.r T5_4.r.l suffix3775 = some suffix3796 := by decide +kernel

private theorem ok_root_9_7_4_b3_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.l.l.v).add T3_9.l.r.v).add T4_7.r.r.v).add T5_4.r.r.v) T1_5.l.r T2_8.l.l T3_9.l.r T4_7.r.r T5_4.r.r suffix3796 = some suffix3827 := by decide +kernel

private theorem ok_root_9_7_4_b3_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.l.r.v).add T3_9.l.l.v).add T4_7.r.l.v).add T5_4.r.l.v) T1_5.l.r T2_8.l.r T3_9.l.l T4_7.r.l T5_4.r.l suffix3827 = some suffix3860 := by decide +kernel

private theorem ok_root_9_7_4_b3_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.l.r.v).add T3_9.l.l.v).add T4_7.r.l.v).add T5_4.r.r.v) T1_5.l.r T2_8.l.r T3_9.l.l T4_7.r.l T5_4.r.r suffix3860 = some suffix3893 := by decide +kernel

private theorem ok_root_9_7_4_b3_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.l.r.v).add T3_9.l.l.v).add T4_7.r.r.v).add T5_4.r.l.v) T1_5.l.r T2_8.l.r T3_9.l.l T4_7.r.r T5_4.r.l suffix3893 = some suffix3926 := by decide +kernel

private theorem ok_root_9_7_4_b3_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.l.r.v).add T3_9.l.l.v).add T4_7.r.r.v).add T5_4.r.r.v) T1_5.l.r T2_8.l.r T3_9.l.l T4_7.r.r T5_4.r.r suffix3926 = some suffix3959 := by decide +kernel

private theorem ok_root_9_7_4_b3_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.l.r.v).add T3_9.l.r.v).add T4_7.r.l.v).add T5_4.r.l.v) T1_5.l.r T2_8.l.r T3_9.l.r T4_7.r.l T5_4.r.l suffix3959 = some suffix3980 := by decide +kernel

private theorem ok_root_9_7_4_b3_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.l.r.v).add T3_9.l.r.v).add T4_7.r.l.v).add T5_4.r.r.v) T1_5.l.r T2_8.l.r T3_9.l.r T4_7.r.l T5_4.r.r suffix3980 = some suffix4003 := by decide +kernel

private theorem ok_root_9_7_4_b3_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.l.r.v).add T3_9.l.r.v).add T4_7.r.r.v).add T5_4.r.l.v) T1_5.l.r T2_8.l.r T3_9.l.r T4_7.r.r T5_4.r.l suffix4003 = some suffix4034 := by decide +kernel

private theorem ok_root_9_7_4_b3_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.l.r.v).add T3_9.l.r.v).add T4_7.r.r.v).add T5_4.r.r.v) T1_5.l.r T2_8.l.r T3_9.l.r T4_7.r.r T5_4.r.r suffix4034 = some suffix4067 := by decide +kernel

private theorem ok_root_9_7_4_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_8.l.v).add T3_9.l.v).add T4_7.r.v).add T5_4.r.v) T1_5.l T2_8.l T3_9.l T4_7.r T5_4.r suffix3219 = some suffix4067 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_5.l T2_8.l T3_9.l T4_7.r T5_4.r suffix3220 = some suffix4067
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3642)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3420)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3352)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3286)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3253)
            · exact ok_root_9_7_4_b3_b0
            · exact ok_root_9_7_4_b3_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3319)
            · exact ok_root_9_7_4_b3_b2
            · exact ok_root_9_7_4_b3_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3354)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3353)
            · exact ok_root_9_7_4_b3_b4
            · exact ok_root_9_7_4_b3_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3387)
            · exact ok_root_9_7_4_b3_b6
            · exact ok_root_9_7_4_b3_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3552)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3486)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3453)
            · exact ok_root_9_7_4_b3_b8
            · exact ok_root_9_7_4_b3_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3519)
            · exact ok_root_9_7_4_b3_b10
            · exact ok_root_9_7_4_b3_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3576)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3575)
            · exact ok_root_9_7_4_b3_b12
            · exact ok_root_9_7_4_b3_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3609)
            · exact ok_root_9_7_4_b3_b14
            · exact ok_root_9_7_4_b3_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3827)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3773)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3707)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3674)
            · exact ok_root_9_7_4_b3_b16
            · exact ok_root_9_7_4_b3_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3740)
            · exact ok_root_9_7_4_b3_b18
            · exact ok_root_9_7_4_b3_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3775)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3774)
            · exact ok_root_9_7_4_b3_b20
            · exact ok_root_9_7_4_b3_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3796)
            · exact ok_root_9_7_4_b3_b22
            · exact ok_root_9_7_4_b3_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3959)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3893)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3860)
            · exact ok_root_9_7_4_b3_b24
            · exact ok_root_9_7_4_b3_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3926)
            · exact ok_root_9_7_4_b3_b26
            · exact ok_root_9_7_4_b3_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4003)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3980)
            · exact ok_root_9_7_4_b3_b28
            · exact ok_root_9_7_4_b3_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4034)
            · exact ok_root_9_7_4_b3_b30
            · exact ok_root_9_7_4_b3_b31

private theorem ok_root_9_7_4_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_8.l.v).add T3_9.r.v).add T4_7.l.v).add T5_4.l.v) T1_5.l T2_8.l T3_9.r T4_7.l T5_4.l suffix4067 = some suffix4068 := by decide +kernel

private theorem ok_root_9_7_4_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_8.l.v).add T3_9.r.v).add T4_7.l.v).add T5_4.r.v) T1_5.l T2_8.l T3_9.r T4_7.l T5_4.r suffix4068 = some suffix4069 := by decide +kernel

private theorem ok_root_9_7_4_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_8.l.v).add T3_9.r.v).add T4_7.r.v).add T5_4.l.v) T1_5.l T2_8.l T3_9.r T4_7.r T5_4.l suffix4069 = some suffix4073 := by decide +kernel

private theorem ok_root_9_7_4_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_8.l.v).add T3_9.r.v).add T4_7.r.v).add T5_4.r.v) T1_5.l T2_8.l T3_9.r T4_7.r T5_4.r suffix4073 = some suffix4142 := by decide +kernel

private theorem ok_root_9_7_4_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_8.r.v).add T3_9.l.v).add T4_7.l.v).add T5_4.l.v) T1_5.l T2_8.r T3_9.l T4_7.l T5_4.l suffix4142 = some suffix4145 := by decide +kernel

private theorem ok_root_9_7_4_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_8.r.v).add T3_9.l.v).add T4_7.l.v).add T5_4.r.v) T1_5.l T2_8.r T3_9.l T4_7.l T5_4.r suffix4145 = some suffix4151 := by decide +kernel

private theorem ok_root_9_7_4_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_8.r.v).add T3_9.l.v).add T4_7.r.v).add T5_4.l.v) T1_5.l T2_8.r T3_9.l T4_7.r T5_4.l suffix4151 = some suffix4160 := by decide +kernel

private theorem ok_root_9_7_4_b11_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.r.l.v).add T3_9.l.l.v).add T4_7.r.l.v).add T5_4.r.l.v) T1_5.l.l T2_8.r.l T3_9.l.l T4_7.r.l T5_4.r.l suffix4161 = some suffix4175 := by decide +kernel

private theorem ok_root_9_7_4_b11_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.r.l.v).add T3_9.l.l.v).add T4_7.r.l.v).add T5_4.r.r.v) T1_5.l.l T2_8.r.l T3_9.l.l T4_7.r.l T5_4.r.r suffix4175 = some suffix4194 := by decide +kernel

private theorem ok_root_9_7_4_b11_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.r.l.v).add T3_9.l.l.v).add T4_7.r.r.v).add T5_4.r.l.v) T1_5.l.l T2_8.r.l T3_9.l.l T4_7.r.r T5_4.r.l suffix4194 = some suffix4217 := by decide +kernel

private theorem ok_root_9_7_4_b11_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.r.l.v).add T3_9.l.l.v).add T4_7.r.r.v).add T5_4.r.r.v) T1_5.l.l T2_8.r.l T3_9.l.l T4_7.r.r T5_4.r.r suffix4217 = some suffix4250 := by decide +kernel

private theorem ok_root_9_7_4_b11_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.r.l.v).add T3_9.l.r.v).add T4_7.r.l.v).add T5_4.r.l.v) T1_5.l.l T2_8.r.l T3_9.l.r T4_7.r.l T5_4.r.l suffix4250 = some suffix4255 := by decide +kernel

private theorem ok_root_9_7_4_b11_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.r.l.v).add T3_9.l.r.v).add T4_7.r.l.v).add T5_4.r.r.v) T1_5.l.l T2_8.r.l T3_9.l.r T4_7.r.l T5_4.r.r suffix4255 = some suffix4256 := by decide +kernel

private theorem ok_root_9_7_4_b11_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.r.l.v).add T3_9.l.r.v).add T4_7.r.r.v).add T5_4.r.l.v) T1_5.l.l T2_8.r.l T3_9.l.r T4_7.r.r T5_4.r.l suffix4256 = some suffix4278 := by decide +kernel

private theorem ok_root_9_7_4_b11_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.r.l.v).add T3_9.l.r.v).add T4_7.r.r.v).add T5_4.r.r.v) T1_5.l.l T2_8.r.l T3_9.l.r T4_7.r.r T5_4.r.r suffix4278 = some suffix4309 := by decide +kernel

private theorem ok_root_9_7_4_b11_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.r.r.v).add T3_9.l.l.v).add T4_7.r.l.v).add T5_4.r.l.v) T1_5.l.l T2_8.r.r T3_9.l.l T4_7.r.l T5_4.r.l suffix4309 = some suffix4309 := by decide +kernel

private theorem ok_root_9_7_4_b11_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.r.r.v).add T3_9.l.l.v).add T4_7.r.l.v).add T5_4.r.r.v) T1_5.l.l T2_8.r.r T3_9.l.l T4_7.r.l T5_4.r.r suffix4309 = some suffix4310 := by decide +kernel

private theorem ok_root_9_7_4_b11_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.r.r.v).add T3_9.l.l.v).add T4_7.r.r.v).add T5_4.r.l.v) T1_5.l.l T2_8.r.r T3_9.l.l T4_7.r.r T5_4.r.l suffix4310 = some suffix4311 := by decide +kernel

private theorem ok_root_9_7_4_b11_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.r.r.v).add T3_9.l.l.v).add T4_7.r.r.v).add T5_4.r.r.v) T1_5.l.l T2_8.r.r T3_9.l.l T4_7.r.r T5_4.r.r suffix4311 = some suffix4312 := by decide +kernel

private theorem ok_root_9_7_4_b11_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.r.r.v).add T3_9.l.r.v).add T4_7.r.l.v).add T5_4.r.l.v) T1_5.l.l T2_8.r.r T3_9.l.r T4_7.r.l T5_4.r.l suffix4312 = some suffix4312 := by decide +kernel

private theorem ok_root_9_7_4_b11_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.r.r.v).add T3_9.l.r.v).add T4_7.r.l.v).add T5_4.r.r.v) T1_5.l.l T2_8.r.r T3_9.l.r T4_7.r.l T5_4.r.r suffix4312 = some suffix4312 := by decide +kernel

private theorem ok_root_9_7_4_b11_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.r.r.v).add T3_9.l.r.v).add T4_7.r.r.v).add T5_4.r.l.v) T1_5.l.l T2_8.r.r T3_9.l.r T4_7.r.r T5_4.r.l suffix4312 = some suffix4313 := by decide +kernel

private theorem ok_root_9_7_4_b11_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.r.r.v).add T3_9.l.r.v).add T4_7.r.r.v).add T5_4.r.r.v) T1_5.l.l T2_8.r.r T3_9.l.r T4_7.r.r T5_4.r.r suffix4313 = some suffix4314 := by decide +kernel

private theorem ok_root_9_7_4_b11_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.r.l.v).add T3_9.l.l.v).add T4_7.r.l.v).add T5_4.r.l.v) T1_5.l.r T2_8.r.l T3_9.l.l T4_7.r.l T5_4.r.l suffix4314 = some suffix4333 := by decide +kernel

private theorem ok_root_9_7_4_b11_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.r.l.v).add T3_9.l.l.v).add T4_7.r.l.v).add T5_4.r.r.v) T1_5.l.r T2_8.r.l T3_9.l.l T4_7.r.l T5_4.r.r suffix4333 = some suffix4353 := by decide +kernel

private theorem ok_root_9_7_4_b11_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.r.l.v).add T3_9.l.l.v).add T4_7.r.r.v).add T5_4.r.l.v) T1_5.l.r T2_8.r.l T3_9.l.l T4_7.r.r T5_4.r.l suffix4353 = some suffix4380 := by decide +kernel

private theorem ok_root_9_7_4_b11_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.r.l.v).add T3_9.l.l.v).add T4_7.r.r.v).add T5_4.r.r.v) T1_5.l.r T2_8.r.l T3_9.l.l T4_7.r.r T5_4.r.r suffix4380 = some suffix4413 := by decide +kernel

private theorem ok_root_9_7_4_b11_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.r.l.v).add T3_9.l.r.v).add T4_7.r.l.v).add T5_4.r.l.v) T1_5.l.r T2_8.r.l T3_9.l.r T4_7.r.l T5_4.r.l suffix4413 = some suffix4422 := by decide +kernel

private theorem ok_root_9_7_4_b11_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.r.l.v).add T3_9.l.r.v).add T4_7.r.l.v).add T5_4.r.r.v) T1_5.l.r T2_8.r.l T3_9.l.r T4_7.r.l T5_4.r.r suffix4422 = some suffix4434 := by decide +kernel

private theorem ok_root_9_7_4_b11_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.r.l.v).add T3_9.l.r.v).add T4_7.r.r.v).add T5_4.r.l.v) T1_5.l.r T2_8.r.l T3_9.l.r T4_7.r.r T5_4.r.l suffix4434 = some suffix4464 := by decide +kernel

private theorem ok_root_9_7_4_b11_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.r.l.v).add T3_9.l.r.v).add T4_7.r.r.v).add T5_4.r.r.v) T1_5.l.r T2_8.r.l T3_9.l.r T4_7.r.r T5_4.r.r suffix4464 = some suffix4497 := by decide +kernel

private theorem ok_root_9_7_4_b11_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.r.r.v).add T3_9.l.l.v).add T4_7.r.l.v).add T5_4.r.l.v) T1_5.l.r T2_8.r.r T3_9.l.l T4_7.r.l T5_4.r.l suffix4497 = some suffix4498 := by decide +kernel

private theorem ok_root_9_7_4_b11_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.r.r.v).add T3_9.l.l.v).add T4_7.r.l.v).add T5_4.r.r.v) T1_5.l.r T2_8.r.r T3_9.l.l T4_7.r.l T5_4.r.r suffix4498 = some suffix4499 := by decide +kernel

private theorem ok_root_9_7_4_b11_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.r.r.v).add T3_9.l.l.v).add T4_7.r.r.v).add T5_4.r.l.v) T1_5.l.r T2_8.r.r T3_9.l.l T4_7.r.r T5_4.r.l suffix4499 = some suffix4500 := by decide +kernel

private theorem ok_root_9_7_4_b11_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.r.r.v).add T3_9.l.l.v).add T4_7.r.r.v).add T5_4.r.r.v) T1_5.l.r T2_8.r.r T3_9.l.l T4_7.r.r T5_4.r.r suffix4500 = some suffix4507 := by decide +kernel

private theorem ok_root_9_7_4_b11_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.r.r.v).add T3_9.l.r.v).add T4_7.r.l.v).add T5_4.r.l.v) T1_5.l.r T2_8.r.r T3_9.l.r T4_7.r.l T5_4.r.l suffix4507 = some suffix4508 := by decide +kernel

private theorem ok_root_9_7_4_b11_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.r.r.v).add T3_9.l.r.v).add T4_7.r.l.v).add T5_4.r.r.v) T1_5.l.r T2_8.r.r T3_9.l.r T4_7.r.l T5_4.r.r suffix4508 = some suffix4509 := by decide +kernel

private theorem ok_root_9_7_4_b11_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.r.r.v).add T3_9.l.r.v).add T4_7.r.r.v).add T5_4.r.l.v) T1_5.l.r T2_8.r.r T3_9.l.r T4_7.r.r T5_4.r.l suffix4509 = some suffix4510 := by decide +kernel

private theorem ok_root_9_7_4_b11_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.r.r.v).add T3_9.l.r.v).add T4_7.r.r.v).add T5_4.r.r.v) T1_5.l.r T2_8.r.r T3_9.l.r T4_7.r.r T5_4.r.r suffix4510 = some suffix4521 := by decide +kernel

private theorem ok_root_9_7_4_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_8.r.v).add T3_9.l.v).add T4_7.r.v).add T5_4.r.v) T1_5.l T2_8.r T3_9.l T4_7.r T5_4.r suffix4160 = some suffix4521 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_5.l T2_8.r T3_9.l T4_7.r T5_4.r suffix4161 = some suffix4521
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4314)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4309)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4250)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4194)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4175)
            · exact ok_root_9_7_4_b11_b0
            · exact ok_root_9_7_4_b11_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4217)
            · exact ok_root_9_7_4_b11_b2
            · exact ok_root_9_7_4_b11_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4256)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4255)
            · exact ok_root_9_7_4_b11_b4
            · exact ok_root_9_7_4_b11_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4278)
            · exact ok_root_9_7_4_b11_b6
            · exact ok_root_9_7_4_b11_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4312)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4310)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4309)
            · exact ok_root_9_7_4_b11_b8
            · exact ok_root_9_7_4_b11_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4311)
            · exact ok_root_9_7_4_b11_b10
            · exact ok_root_9_7_4_b11_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4312)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4312)
            · exact ok_root_9_7_4_b11_b12
            · exact ok_root_9_7_4_b11_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4313)
            · exact ok_root_9_7_4_b11_b14
            · exact ok_root_9_7_4_b11_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4497)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4413)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4353)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4333)
            · exact ok_root_9_7_4_b11_b16
            · exact ok_root_9_7_4_b11_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4380)
            · exact ok_root_9_7_4_b11_b18
            · exact ok_root_9_7_4_b11_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4434)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4422)
            · exact ok_root_9_7_4_b11_b20
            · exact ok_root_9_7_4_b11_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4464)
            · exact ok_root_9_7_4_b11_b22
            · exact ok_root_9_7_4_b11_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4507)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4499)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4498)
            · exact ok_root_9_7_4_b11_b24
            · exact ok_root_9_7_4_b11_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4500)
            · exact ok_root_9_7_4_b11_b26
            · exact ok_root_9_7_4_b11_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4509)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4508)
            · exact ok_root_9_7_4_b11_b28
            · exact ok_root_9_7_4_b11_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4510)
            · exact ok_root_9_7_4_b11_b30
            · exact ok_root_9_7_4_b11_b31

private theorem ok_root_9_7_4_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_8.r.v).add T3_9.r.v).add T4_7.l.v).add T5_4.l.v) T1_5.l T2_8.r T3_9.r T4_7.l T5_4.l suffix4521 = some suffix4522 := by decide +kernel

private theorem ok_root_9_7_4_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_8.r.v).add T3_9.r.v).add T4_7.l.v).add T5_4.r.v) T1_5.l T2_8.r T3_9.r T4_7.l T5_4.r suffix4522 = some suffix4523 := by decide +kernel

private theorem ok_root_9_7_4_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_8.r.v).add T3_9.r.v).add T4_7.r.v).add T5_4.l.v) T1_5.l T2_8.r T3_9.r T4_7.r T5_4.l suffix4523 = some suffix4526 := by decide +kernel

private theorem ok_root_9_7_4_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_8.r.v).add T3_9.r.v).add T4_7.r.v).add T5_4.r.v) T1_5.l T2_8.r T3_9.r T4_7.r T5_4.r suffix4526 = some suffix4591 := by decide +kernel

private theorem ok_root_9_7_4_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_8.l.v).add T3_9.l.v).add T4_7.l.v).add T5_4.l.v) T1_5.r T2_8.l T3_9.l T4_7.l T5_4.l suffix4591 = some suffix4593 := by decide +kernel

private theorem ok_root_9_7_4_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_8.l.v).add T3_9.l.v).add T4_7.l.v).add T5_4.r.v) T1_5.r T2_8.l T3_9.l T4_7.l T5_4.r suffix4593 = some suffix4598 := by decide +kernel

private theorem ok_root_9_7_4_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_8.l.v).add T3_9.l.v).add T4_7.r.v).add T5_4.l.v) T1_5.r T2_8.l T3_9.l T4_7.r T5_4.l suffix4598 = some suffix4605 := by decide +kernel

private theorem ok_root_9_7_4_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_8.l.v).add T3_9.l.v).add T4_7.r.v).add T5_4.r.v) T1_5.r T2_8.l T3_9.l T4_7.r T5_4.r suffix4605 = some suffix4814 := by decide +kernel

private theorem ok_root_9_7_4_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_8.l.v).add T3_9.r.v).add T4_7.l.v).add T5_4.l.v) T1_5.r T2_8.l T3_9.r T4_7.l T5_4.l suffix4814 = some suffix4814 := by decide +kernel

private theorem ok_root_9_7_4_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_8.l.v).add T3_9.r.v).add T4_7.l.v).add T5_4.r.v) T1_5.r T2_8.l T3_9.r T4_7.l T5_4.r suffix4814 = some suffix4814 := by decide +kernel

private theorem ok_root_9_7_4_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_8.l.v).add T3_9.r.v).add T4_7.r.v).add T5_4.l.v) T1_5.r T2_8.l T3_9.r T4_7.r T5_4.l suffix4814 = some suffix4815 := by decide +kernel

private theorem ok_root_9_7_4_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_8.l.v).add T3_9.r.v).add T4_7.r.v).add T5_4.r.v) T1_5.r T2_8.l T3_9.r T4_7.r T5_4.r suffix4815 = some suffix4820 := by decide +kernel

private theorem ok_root_9_7_4_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_8.r.v).add T3_9.l.v).add T4_7.l.v).add T5_4.l.v) T1_5.r T2_8.r T3_9.l T4_7.l T5_4.l suffix4820 = some suffix4821 := by decide +kernel

private theorem ok_root_9_7_4_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_8.r.v).add T3_9.l.v).add T4_7.l.v).add T5_4.r.v) T1_5.r T2_8.r T3_9.l T4_7.l T5_4.r suffix4821 = some suffix4824 := by decide +kernel

private theorem ok_root_9_7_4_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_8.r.v).add T3_9.l.v).add T4_7.r.v).add T5_4.l.v) T1_5.r T2_8.r T3_9.l T4_7.r T5_4.l suffix4824 = some suffix4829 := by decide +kernel

private theorem ok_root_9_7_4_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_8.r.v).add T3_9.l.v).add T4_7.r.v).add T5_4.r.v) T1_5.r T2_8.r T3_9.l T4_7.r T5_4.r suffix4829 = some suffix4947 := by decide +kernel

private theorem ok_root_9_7_4_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_8.r.v).add T3_9.r.v).add T4_7.l.v).add T5_4.l.v) T1_5.r T2_8.r T3_9.r T4_7.l T5_4.l suffix4947 = some suffix4948 := by decide +kernel

private theorem ok_root_9_7_4_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_8.r.v).add T3_9.r.v).add T4_7.l.v).add T5_4.r.v) T1_5.r T2_8.r T3_9.r T4_7.l T5_4.r suffix4948 = some suffix4949 := by decide +kernel

private theorem ok_root_9_7_4_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_8.r.v).add T3_9.r.v).add T4_7.r.v).add T5_4.l.v) T1_5.r T2_8.r T3_9.r T4_7.r T5_4.l suffix4949 = some suffix4950 := by decide +kernel

private theorem ok_root_9_7_4_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_8.r.v).add T3_9.r.v).add T4_7.r.v).add T5_4.r.v) T1_5.r T2_8.r T3_9.r T4_7.r T5_4.r suffix4950 = some suffix4971 := by decide +kernel

private theorem ok_root_9_7_4 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_5.v).add T2_8.v).add T3_9.v).add T4_7.v).add T5_4.v) T1_5 T2_8 T3_9 T4_7 T5_4 suffix3145 = some suffix4971 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_5 T2_8 T3_9 T4_7 T5_4 suffix3146 = some suffix4971
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4591)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4142)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4067)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3184)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3157)
            · exact ok_root_9_7_4_b0
            · exact ok_root_9_7_4_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3219)
            · exact ok_root_9_7_4_b2
            · exact ok_root_9_7_4_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4069)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4068)
            · exact ok_root_9_7_4_b4
            · exact ok_root_9_7_4_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4073)
            · exact ok_root_9_7_4_b6
            · exact ok_root_9_7_4_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4521)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4151)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4145)
            · exact ok_root_9_7_4_b8
            · exact ok_root_9_7_4_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4160)
            · exact ok_root_9_7_4_b10
            · exact ok_root_9_7_4_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4523)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4522)
            · exact ok_root_9_7_4_b12
            · exact ok_root_9_7_4_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4526)
            · exact ok_root_9_7_4_b14
            · exact ok_root_9_7_4_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4820)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4814)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4598)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4593)
            · exact ok_root_9_7_4_b16
            · exact ok_root_9_7_4_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4605)
            · exact ok_root_9_7_4_b18
            · exact ok_root_9_7_4_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4814)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4814)
            · exact ok_root_9_7_4_b20
            · exact ok_root_9_7_4_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4815)
            · exact ok_root_9_7_4_b22
            · exact ok_root_9_7_4_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4947)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4824)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4821)
            · exact ok_root_9_7_4_b24
            · exact ok_root_9_7_4_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4829)
            · exact ok_root_9_7_4_b26
            · exact ok_root_9_7_4_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4949)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4948)
            · exact ok_root_9_7_4_b28
            · exact ok_root_9_7_4_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4950)
            · exact ok_root_9_7_4_b30
            · exact ok_root_9_7_4_b31

private theorem ok_root_9_7_5_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_8.l.v).add T3_9.l.v).add T4_7.l.v).add T5_5.l.v) T1_5.l T2_8.l T3_9.l T4_7.l T5_5.l suffix4972 = some suffix4973 := by decide +kernel

private theorem ok_root_9_7_5_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_8.l.v).add T3_9.l.v).add T4_7.l.v).add T5_5.r.v) T1_5.l T2_8.l T3_9.l T4_7.l T5_5.r suffix4973 = some suffix4973 := by decide +kernel

private theorem ok_root_9_7_5_b2_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.l.l.v).add T3_9.l.l.v).add T4_7.r.l.v).add T5_5.l.l.v) T1_5.l.l T2_8.l.l T3_9.l.l T4_7.r.l T5_5.l.l suffix4974 = some suffix4975 := by decide +kernel

private theorem ok_root_9_7_5_b2_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.l.l.v).add T3_9.l.l.v).add T4_7.r.l.v).add T5_5.l.r.v) T1_5.l.l T2_8.l.l T3_9.l.l T4_7.r.l T5_5.l.r suffix4975 = some suffix4976 := by decide +kernel

private theorem ok_root_9_7_5_b2_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.l.l.v).add T3_9.l.l.v).add T4_7.r.r.v).add T5_5.l.l.v) T1_5.l.l T2_8.l.l T3_9.l.l T4_7.r.r T5_5.l.l suffix4976 = some suffix5009 := by decide +kernel

private theorem ok_root_9_7_5_b2_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.l.l.v).add T3_9.l.l.v).add T4_7.r.r.v).add T5_5.l.r.v) T1_5.l.l T2_8.l.l T3_9.l.l T4_7.r.r T5_5.l.r suffix5009 = some suffix5042 := by decide +kernel

private theorem ok_root_9_7_5_b2_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.l.l.v).add T3_9.l.r.v).add T4_7.r.l.v).add T5_5.l.l.v) T1_5.l.l T2_8.l.l T3_9.l.r T4_7.r.l T5_5.l.l suffix5042 = some suffix5043 := by decide +kernel

private theorem ok_root_9_7_5_b2_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.l.l.v).add T3_9.l.r.v).add T4_7.r.l.v).add T5_5.l.r.v) T1_5.l.l T2_8.l.l T3_9.l.r T4_7.r.l T5_5.l.r suffix5043 = some suffix5044 := by decide +kernel

private theorem ok_root_9_7_5_b2_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.l.l.v).add T3_9.l.r.v).add T4_7.r.r.v).add T5_5.l.l.v) T1_5.l.l T2_8.l.l T3_9.l.r T4_7.r.r T5_5.l.l suffix5044 = some suffix5077 := by decide +kernel

private theorem ok_root_9_7_5_b2_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.l.l.v).add T3_9.l.r.v).add T4_7.r.r.v).add T5_5.l.r.v) T1_5.l.l T2_8.l.l T3_9.l.r T4_7.r.r T5_5.l.r suffix5077 = some suffix5078 := by decide +kernel

private theorem ok_root_9_7_5_b2_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.l.r.v).add T3_9.l.l.v).add T4_7.r.l.v).add T5_5.l.l.v) T1_5.l.l T2_8.l.r T3_9.l.l T4_7.r.l T5_5.l.l suffix5078 = some suffix5079 := by decide +kernel

private theorem ok_root_9_7_5_b2_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.l.r.v).add T3_9.l.l.v).add T4_7.r.l.v).add T5_5.l.r.v) T1_5.l.l T2_8.l.r T3_9.l.l T4_7.r.l T5_5.l.r suffix5079 = some suffix5080 := by decide +kernel

private theorem ok_root_9_7_5_b2_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.l.r.v).add T3_9.l.l.v).add T4_7.r.r.v).add T5_5.l.l.v) T1_5.l.l T2_8.l.r T3_9.l.l T4_7.r.r T5_5.l.l suffix5080 = some suffix5113 := by decide +kernel

private theorem ok_root_9_7_5_b2_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.l.r.v).add T3_9.l.l.v).add T4_7.r.r.v).add T5_5.l.r.v) T1_5.l.l T2_8.l.r T3_9.l.l T4_7.r.r T5_5.l.r suffix5113 = some suffix5114 := by decide +kernel

private theorem ok_root_9_7_5_b2_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.l.r.v).add T3_9.l.r.v).add T4_7.r.l.v).add T5_5.l.l.v) T1_5.l.l T2_8.l.r T3_9.l.r T4_7.r.l T5_5.l.l suffix5114 = some suffix5115 := by decide +kernel

private theorem ok_root_9_7_5_b2_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.l.r.v).add T3_9.l.r.v).add T4_7.r.l.v).add T5_5.l.r.v) T1_5.l.l T2_8.l.r T3_9.l.r T4_7.r.l T5_5.l.r suffix5115 = some suffix5116 := by decide +kernel

private theorem ok_root_9_7_5_b2_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.l.r.v).add T3_9.l.r.v).add T4_7.r.r.v).add T5_5.l.l.v) T1_5.l.l T2_8.l.r T3_9.l.r T4_7.r.r T5_5.l.l suffix5116 = some suffix5149 := by decide +kernel

private theorem ok_root_9_7_5_b2_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.l.r.v).add T3_9.l.r.v).add T4_7.r.r.v).add T5_5.l.r.v) T1_5.l.l T2_8.l.r T3_9.l.r T4_7.r.r T5_5.l.r suffix5149 = some suffix5150 := by decide +kernel

private theorem ok_root_9_7_5_b2_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.l.l.v).add T3_9.l.l.v).add T4_7.r.l.v).add T5_5.l.l.v) T1_5.l.r T2_8.l.l T3_9.l.l T4_7.r.l T5_5.l.l suffix5150 = some suffix5151 := by decide +kernel

private theorem ok_root_9_7_5_b2_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.l.l.v).add T3_9.l.l.v).add T4_7.r.l.v).add T5_5.l.r.v) T1_5.l.r T2_8.l.l T3_9.l.l T4_7.r.l T5_5.l.r suffix5151 = some suffix5152 := by decide +kernel

private theorem ok_root_9_7_5_b2_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.l.l.v).add T3_9.l.l.v).add T4_7.r.r.v).add T5_5.l.l.v) T1_5.l.r T2_8.l.l T3_9.l.l T4_7.r.r T5_5.l.l suffix5152 = some suffix5185 := by decide +kernel

private theorem ok_root_9_7_5_b2_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.l.l.v).add T3_9.l.l.v).add T4_7.r.r.v).add T5_5.l.r.v) T1_5.l.r T2_8.l.l T3_9.l.l T4_7.r.r T5_5.l.r suffix5185 = some suffix5186 := by decide +kernel

private theorem ok_root_9_7_5_b2_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.l.l.v).add T3_9.l.r.v).add T4_7.r.l.v).add T5_5.l.l.v) T1_5.l.r T2_8.l.l T3_9.l.r T4_7.r.l T5_5.l.l suffix5186 = some suffix5187 := by decide +kernel

private theorem ok_root_9_7_5_b2_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.l.l.v).add T3_9.l.r.v).add T4_7.r.l.v).add T5_5.l.r.v) T1_5.l.r T2_8.l.l T3_9.l.r T4_7.r.l T5_5.l.r suffix5187 = some suffix5187 := by decide +kernel

private theorem ok_root_9_7_5_b2_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.l.l.v).add T3_9.l.r.v).add T4_7.r.r.v).add T5_5.l.l.v) T1_5.l.r T2_8.l.l T3_9.l.r T4_7.r.r T5_5.l.l suffix5187 = some suffix5218 := by decide +kernel

private theorem ok_root_9_7_5_b2_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.l.l.v).add T3_9.l.r.v).add T4_7.r.r.v).add T5_5.l.r.v) T1_5.l.r T2_8.l.l T3_9.l.r T4_7.r.r T5_5.l.r suffix5218 = some suffix5219 := by decide +kernel

private theorem ok_root_9_7_5_b2_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.l.r.v).add T3_9.l.l.v).add T4_7.r.l.v).add T5_5.l.l.v) T1_5.l.r T2_8.l.r T3_9.l.l T4_7.r.l T5_5.l.l suffix5219 = some suffix5220 := by decide +kernel

private theorem ok_root_9_7_5_b2_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.l.r.v).add T3_9.l.l.v).add T4_7.r.l.v).add T5_5.l.r.v) T1_5.l.r T2_8.l.r T3_9.l.l T4_7.r.l T5_5.l.r suffix5220 = some suffix5221 := by decide +kernel

private theorem ok_root_9_7_5_b2_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.l.r.v).add T3_9.l.l.v).add T4_7.r.r.v).add T5_5.l.l.v) T1_5.l.r T2_8.l.r T3_9.l.l T4_7.r.r T5_5.l.l suffix5221 = some suffix5254 := by decide +kernel

private theorem ok_root_9_7_5_b2_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.l.r.v).add T3_9.l.l.v).add T4_7.r.r.v).add T5_5.l.r.v) T1_5.l.r T2_8.l.r T3_9.l.l T4_7.r.r T5_5.l.r suffix5254 = some suffix5255 := by decide +kernel

private theorem ok_root_9_7_5_b2_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.l.r.v).add T3_9.l.r.v).add T4_7.r.l.v).add T5_5.l.l.v) T1_5.l.r T2_8.l.r T3_9.l.r T4_7.r.l T5_5.l.l suffix5255 = some suffix5256 := by decide +kernel

private theorem ok_root_9_7_5_b2_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.l.r.v).add T3_9.l.r.v).add T4_7.r.l.v).add T5_5.l.r.v) T1_5.l.r T2_8.l.r T3_9.l.r T4_7.r.l T5_5.l.r suffix5256 = some suffix5257 := by decide +kernel

private theorem ok_root_9_7_5_b2_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.l.r.v).add T3_9.l.r.v).add T4_7.r.r.v).add T5_5.l.l.v) T1_5.l.r T2_8.l.r T3_9.l.r T4_7.r.r T5_5.l.l suffix5257 = some suffix5290 := by decide +kernel

private theorem ok_root_9_7_5_b2_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.l.r.v).add T3_9.l.r.v).add T4_7.r.r.v).add T5_5.l.r.v) T1_5.l.r T2_8.l.r T3_9.l.r T4_7.r.r T5_5.l.r suffix5290 = some suffix5291 := by decide +kernel

private theorem ok_root_9_7_5_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_8.l.v).add T3_9.l.v).add T4_7.r.v).add T5_5.l.v) T1_5.l T2_8.l T3_9.l T4_7.r T5_5.l suffix4973 = some suffix5291 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_5.l T2_8.l T3_9.l T4_7.r T5_5.l suffix4974 = some suffix5291
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5150)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5078)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5042)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4976)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4975)
            · exact ok_root_9_7_5_b2_b0
            · exact ok_root_9_7_5_b2_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5009)
            · exact ok_root_9_7_5_b2_b2
            · exact ok_root_9_7_5_b2_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5044)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5043)
            · exact ok_root_9_7_5_b2_b4
            · exact ok_root_9_7_5_b2_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5077)
            · exact ok_root_9_7_5_b2_b6
            · exact ok_root_9_7_5_b2_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5114)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5080)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5079)
            · exact ok_root_9_7_5_b2_b8
            · exact ok_root_9_7_5_b2_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5113)
            · exact ok_root_9_7_5_b2_b10
            · exact ok_root_9_7_5_b2_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5116)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5115)
            · exact ok_root_9_7_5_b2_b12
            · exact ok_root_9_7_5_b2_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5149)
            · exact ok_root_9_7_5_b2_b14
            · exact ok_root_9_7_5_b2_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5219)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5186)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5152)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5151)
            · exact ok_root_9_7_5_b2_b16
            · exact ok_root_9_7_5_b2_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5185)
            · exact ok_root_9_7_5_b2_b18
            · exact ok_root_9_7_5_b2_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5187)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5187)
            · exact ok_root_9_7_5_b2_b20
            · exact ok_root_9_7_5_b2_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5218)
            · exact ok_root_9_7_5_b2_b22
            · exact ok_root_9_7_5_b2_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5255)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5221)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5220)
            · exact ok_root_9_7_5_b2_b24
            · exact ok_root_9_7_5_b2_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5254)
            · exact ok_root_9_7_5_b2_b26
            · exact ok_root_9_7_5_b2_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5257)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5256)
            · exact ok_root_9_7_5_b2_b28
            · exact ok_root_9_7_5_b2_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5290)
            · exact ok_root_9_7_5_b2_b30
            · exact ok_root_9_7_5_b2_b31

private theorem ok_root_9_7_5_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_8.l.v).add T3_9.l.v).add T4_7.r.v).add T5_5.r.v) T1_5.l T2_8.l T3_9.l T4_7.r T5_5.r suffix5291 = some suffix5300 := by decide +kernel

private theorem ok_root_9_7_5_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_8.l.v).add T3_9.r.v).add T4_7.l.v).add T5_5.l.v) T1_5.l T2_8.l T3_9.r T4_7.l T5_5.l suffix5300 = some suffix5300 := by decide +kernel

private theorem ok_root_9_7_5_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_8.l.v).add T3_9.r.v).add T4_7.l.v).add T5_5.r.v) T1_5.l T2_8.l T3_9.r T4_7.l T5_5.r suffix5300 = some suffix5300 := by decide +kernel

private theorem ok_root_9_7_5_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_8.l.v).add T3_9.r.v).add T4_7.r.v).add T5_5.l.v) T1_5.l T2_8.l T3_9.r T4_7.r T5_5.l suffix5300 = some suffix5313 := by decide +kernel

private theorem ok_root_9_7_5_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_8.l.v).add T3_9.r.v).add T4_7.r.v).add T5_5.r.v) T1_5.l T2_8.l T3_9.r T4_7.r T5_5.r suffix5313 = some suffix5314 := by decide +kernel

private theorem ok_root_9_7_5_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_8.r.v).add T3_9.l.v).add T4_7.l.v).add T5_5.l.v) T1_5.l T2_8.r T3_9.l T4_7.l T5_5.l suffix5314 = some suffix5315 := by decide +kernel

private theorem ok_root_9_7_5_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_8.r.v).add T3_9.l.v).add T4_7.l.v).add T5_5.r.v) T1_5.l T2_8.r T3_9.l T4_7.l T5_5.r suffix5315 = some suffix5315 := by decide +kernel

private theorem ok_root_9_7_5_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_8.r.v).add T3_9.l.v).add T4_7.r.v).add T5_5.l.v) T1_5.l T2_8.r T3_9.l T4_7.r T5_5.l suffix5315 = some suffix5438 := by decide +kernel

private theorem ok_root_9_7_5_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_8.r.v).add T3_9.l.v).add T4_7.r.v).add T5_5.r.v) T1_5.l T2_8.r T3_9.l T4_7.r T5_5.r suffix5438 = some suffix5439 := by decide +kernel

private theorem ok_root_9_7_5_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_8.r.v).add T3_9.r.v).add T4_7.l.v).add T5_5.l.v) T1_5.l T2_8.r T3_9.r T4_7.l T5_5.l suffix5439 = some suffix5439 := by decide +kernel

private theorem ok_root_9_7_5_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_8.r.v).add T3_9.r.v).add T4_7.l.v).add T5_5.r.v) T1_5.l T2_8.r T3_9.r T4_7.l T5_5.r suffix5439 = some suffix5439 := by decide +kernel

private theorem ok_root_9_7_5_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_8.r.v).add T3_9.r.v).add T4_7.r.v).add T5_5.l.v) T1_5.l T2_8.r T3_9.r T4_7.r T5_5.l suffix5439 = some suffix5462 := by decide +kernel

private theorem ok_root_9_7_5_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_8.r.v).add T3_9.r.v).add T4_7.r.v).add T5_5.r.v) T1_5.l T2_8.r T3_9.r T4_7.r T5_5.r suffix5462 = some suffix5463 := by decide +kernel

private theorem ok_root_9_7_5_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_8.l.v).add T3_9.l.v).add T4_7.l.v).add T5_5.l.v) T1_5.r T2_8.l T3_9.l T4_7.l T5_5.l suffix5463 = some suffix5464 := by decide +kernel

private theorem ok_root_9_7_5_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_8.l.v).add T3_9.l.v).add T4_7.l.v).add T5_5.r.v) T1_5.r T2_8.l T3_9.l T4_7.l T5_5.r suffix5464 = some suffix5464 := by decide +kernel

private theorem ok_root_9_7_5_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_8.l.v).add T3_9.l.v).add T4_7.r.v).add T5_5.l.v) T1_5.r T2_8.l T3_9.l T4_7.r T5_5.l suffix5464 = some suffix5508 := by decide +kernel

private theorem ok_root_9_7_5_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_8.l.v).add T3_9.l.v).add T4_7.r.v).add T5_5.r.v) T1_5.r T2_8.l T3_9.l T4_7.r T5_5.r suffix5508 = some suffix5509 := by decide +kernel

private theorem ok_root_9_7_5_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_8.l.v).add T3_9.r.v).add T4_7.l.v).add T5_5.l.v) T1_5.r T2_8.l T3_9.r T4_7.l T5_5.l suffix5509 = some suffix5509 := by decide +kernel

private theorem ok_root_9_7_5_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_8.l.v).add T3_9.r.v).add T4_7.l.v).add T5_5.r.v) T1_5.r T2_8.l T3_9.r T4_7.l T5_5.r suffix5509 = some suffix5509 := by decide +kernel

private theorem ok_root_9_7_5_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_8.l.v).add T3_9.r.v).add T4_7.r.v).add T5_5.l.v) T1_5.r T2_8.l T3_9.r T4_7.r T5_5.l suffix5509 = some suffix5513 := by decide +kernel

private theorem ok_root_9_7_5_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_8.l.v).add T3_9.r.v).add T4_7.r.v).add T5_5.r.v) T1_5.r T2_8.l T3_9.r T4_7.r T5_5.r suffix5513 = some suffix5513 := by decide +kernel

private theorem ok_root_9_7_5_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_8.r.v).add T3_9.l.v).add T4_7.l.v).add T5_5.l.v) T1_5.r T2_8.r T3_9.l T4_7.l T5_5.l suffix5513 = some suffix5514 := by decide +kernel

private theorem ok_root_9_7_5_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_8.r.v).add T3_9.l.v).add T4_7.l.v).add T5_5.r.v) T1_5.r T2_8.r T3_9.l T4_7.l T5_5.r suffix5514 = some suffix5514 := by decide +kernel

private theorem ok_root_9_7_5_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_8.r.v).add T3_9.l.v).add T4_7.r.v).add T5_5.l.v) T1_5.r T2_8.r T3_9.l T4_7.r T5_5.l suffix5514 = some suffix5557 := by decide +kernel

private theorem ok_root_9_7_5_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_8.r.v).add T3_9.l.v).add T4_7.r.v).add T5_5.r.v) T1_5.r T2_8.r T3_9.l T4_7.r T5_5.r suffix5557 = some suffix5558 := by decide +kernel

private theorem ok_root_9_7_5_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_8.r.v).add T3_9.r.v).add T4_7.l.v).add T5_5.l.v) T1_5.r T2_8.r T3_9.r T4_7.l T5_5.l suffix5558 = some suffix5558 := by decide +kernel

private theorem ok_root_9_7_5_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_8.r.v).add T3_9.r.v).add T4_7.l.v).add T5_5.r.v) T1_5.r T2_8.r T3_9.r T4_7.l T5_5.r suffix5558 = some suffix5558 := by decide +kernel

private theorem ok_root_9_7_5_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_8.r.v).add T3_9.r.v).add T4_7.r.v).add T5_5.l.v) T1_5.r T2_8.r T3_9.r T4_7.r T5_5.l suffix5558 = some suffix5565 := by decide +kernel

private theorem ok_root_9_7_5_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_8.r.v).add T3_9.r.v).add T4_7.r.v).add T5_5.r.v) T1_5.r T2_8.r T3_9.r T4_7.r T5_5.r suffix5565 = some suffix5566 := by decide +kernel

private theorem ok_root_9_7_5 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_5.v).add T2_8.v).add T3_9.v).add T4_7.v).add T5_5.v) T1_5 T2_8 T3_9 T4_7 T5_5 suffix4971 = some suffix5566 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_5 T2_8 T3_9 T4_7 T5_5 suffix4972 = some suffix5566
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5463)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5314)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5300)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4973)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4973)
            · exact ok_root_9_7_5_b0
            · exact ok_root_9_7_5_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5291)
            · exact ok_root_9_7_5_b2
            · exact ok_root_9_7_5_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5300)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5300)
            · exact ok_root_9_7_5_b4
            · exact ok_root_9_7_5_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5313)
            · exact ok_root_9_7_5_b6
            · exact ok_root_9_7_5_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5439)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5315)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5315)
            · exact ok_root_9_7_5_b8
            · exact ok_root_9_7_5_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5438)
            · exact ok_root_9_7_5_b10
            · exact ok_root_9_7_5_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5439)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5439)
            · exact ok_root_9_7_5_b12
            · exact ok_root_9_7_5_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5462)
            · exact ok_root_9_7_5_b14
            · exact ok_root_9_7_5_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5513)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5509)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5464)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5464)
            · exact ok_root_9_7_5_b16
            · exact ok_root_9_7_5_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5508)
            · exact ok_root_9_7_5_b18
            · exact ok_root_9_7_5_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5509)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5509)
            · exact ok_root_9_7_5_b20
            · exact ok_root_9_7_5_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5513)
            · exact ok_root_9_7_5_b22
            · exact ok_root_9_7_5_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5558)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5514)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5514)
            · exact ok_root_9_7_5_b24
            · exact ok_root_9_7_5_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5557)
            · exact ok_root_9_7_5_b26
            · exact ok_root_9_7_5_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5558)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5558)
            · exact ok_root_9_7_5_b28
            · exact ok_root_9_7_5_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5565)
            · exact ok_root_9_7_5_b30
            · exact ok_root_9_7_5_b31

private theorem ok_root_9_7_6 : run_root_9_7 T5_6 suffix5566 = some suffix5567 := by decide +kernel

private theorem ok_root_9_7_7 : run_root_9_7 T5_7 suffix5567 = some suffix5567 := by decide +kernel

private theorem ok_root_9_7_8 : run_root_9_7 T5_8 suffix5567 = some suffix5567 := by decide +kernel

private theorem ok_root_9_7_9 : run_root_9_7 T5_9 suffix5567 = some suffix5567 := by decide +kernel

private theorem ok_root_9_7_10 : run_root_9_7 T5_10 suffix5567 = some suffix5567 := by decide +kernel

private theorem ok_root_9_7_11 : run_root_9_7 T5_11 suffix5567 = some suffix5567 := by decide +kernel

private theorem ok_root_9_7 : run_root_9 T4_7 suffix3139 = some suffix5567 := by
  have h12 : allH [] run_root_9_7 suffix5567 = some suffix5567 := rfl
  have h11 := prepend (f := run_root_9_7) ok_root_9_7_11 h12
  have h10 := prepend (f := run_root_9_7) ok_root_9_7_10 h11
  have h9 := prepend (f := run_root_9_7) ok_root_9_7_9 h10
  have h8 := prepend (f := run_root_9_7) ok_root_9_7_8 h9
  have h7 := prepend (f := run_root_9_7) ok_root_9_7_7 h8
  have h6 := prepend (f := run_root_9_7) ok_root_9_7_6 h7
  have h5 := prepend (f := run_root_9_7) ok_root_9_7_5 h6
  have h4 := prepend (f := run_root_9_7) ok_root_9_7_4 h5
  have h3 := prepend (f := run_root_9_7) ok_root_9_7_3 h4
  have h2 := prepend (f := run_root_9_7) ok_root_9_7_2 h3
  have h1 := prepend (f := run_root_9_7) ok_root_9_7_1 h2
  have h0 := prepend (f := run_root_9_7) ok_root_9_7_0 h1
  exact h0

private noncomputable def run_root_9_8 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_5.v).add T2_8.v).add T3_9.v).add T4_8.v).add v.v) T1_5 T2_8 T3_9 T4_8 v

private theorem ok_root_9_8_0 : run_root_9_8 T5_0 suffix5567 = some suffix5567 := by decide +kernel

private theorem ok_root_9_8_1 : run_root_9_8 T5_1 suffix5567 = some suffix5567 := by decide +kernel

private theorem ok_root_9_8_2 : run_root_9_8 T5_2 suffix5567 = some suffix5567 := by decide +kernel

private theorem ok_root_9_8_3 : run_root_9_8 T5_3 suffix5567 = some suffix5568 := by decide +kernel

private theorem ok_root_9_8_4_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_8.l.v).add T3_9.l.v).add T4_8.l.v).add T5_4.l.v) T1_5.l T2_8.l T3_9.l T4_8.l T5_4.l suffix5569 = some suffix5570 := by decide +kernel

private theorem ok_root_9_8_4_b1_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.l.l.v).add T3_9.l.l.v).add T4_8.l.l.v).add T5_4.r.l.v) T1_5.l.l T2_8.l.l T3_9.l.l T4_8.l.l T5_4.r.l suffix5571 = some suffix5604 := by decide +kernel

private theorem ok_root_9_8_4_b1_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.l.l.v).add T3_9.l.l.v).add T4_8.l.l.v).add T5_4.r.r.v) T1_5.l.l T2_8.l.l T3_9.l.l T4_8.l.l T5_4.r.r suffix5604 = some suffix5637 := by decide +kernel

private theorem ok_root_9_8_4_b1_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.l.l.v).add T3_9.l.l.v).add T4_8.l.r.v).add T5_4.r.l.v) T1_5.l.l T2_8.l.l T3_9.l.l T4_8.l.r T5_4.r.l suffix5637 = some suffix5638 := by decide +kernel

private theorem ok_root_9_8_4_b1_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.l.l.v).add T3_9.l.l.v).add T4_8.l.r.v).add T5_4.r.r.v) T1_5.l.l T2_8.l.l T3_9.l.l T4_8.l.r T5_4.r.r suffix5638 = some suffix5671 := by decide +kernel

private theorem ok_root_9_8_4_b1_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.l.l.v).add T3_9.l.r.v).add T4_8.l.l.v).add T5_4.r.l.v) T1_5.l.l T2_8.l.l T3_9.l.r T4_8.l.l T5_4.r.l suffix5671 = some suffix5704 := by decide +kernel

private theorem ok_root_9_8_4_b1_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.l.l.v).add T3_9.l.r.v).add T4_8.l.l.v).add T5_4.r.r.v) T1_5.l.l T2_8.l.l T3_9.l.r T4_8.l.l T5_4.r.r suffix5704 = some suffix5737 := by decide +kernel

private theorem ok_root_9_8_4_b1_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.l.l.v).add T3_9.l.r.v).add T4_8.l.r.v).add T5_4.r.l.v) T1_5.l.l T2_8.l.l T3_9.l.r T4_8.l.r T5_4.r.l suffix5737 = some suffix5738 := by decide +kernel

private theorem ok_root_9_8_4_b1_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.l.l.v).add T3_9.l.r.v).add T4_8.l.r.v).add T5_4.r.r.v) T1_5.l.l T2_8.l.l T3_9.l.r T4_8.l.r T5_4.r.r suffix5738 = some suffix5771 := by decide +kernel

private theorem ok_root_9_8_4_b1_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.l.r.v).add T3_9.l.l.v).add T4_8.l.l.v).add T5_4.r.l.v) T1_5.l.l T2_8.l.r T3_9.l.l T4_8.l.l T5_4.r.l suffix5771 = some suffix5804 := by decide +kernel

private theorem ok_root_9_8_4_b1_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.l.r.v).add T3_9.l.l.v).add T4_8.l.l.v).add T5_4.r.r.v) T1_5.l.l T2_8.l.r T3_9.l.l T4_8.l.l T5_4.r.r suffix5804 = some suffix5837 := by decide +kernel

private theorem ok_root_9_8_4_b1_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.l.r.v).add T3_9.l.l.v).add T4_8.l.r.v).add T5_4.r.l.v) T1_5.l.l T2_8.l.r T3_9.l.l T4_8.l.r T5_4.r.l suffix5837 = some suffix5838 := by decide +kernel

private theorem ok_root_9_8_4_b1_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.l.r.v).add T3_9.l.l.v).add T4_8.l.r.v).add T5_4.r.r.v) T1_5.l.l T2_8.l.r T3_9.l.l T4_8.l.r T5_4.r.r suffix5838 = some suffix5871 := by decide +kernel

private theorem ok_root_9_8_4_b1_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.l.r.v).add T3_9.l.r.v).add T4_8.l.l.v).add T5_4.r.l.v) T1_5.l.l T2_8.l.r T3_9.l.r T4_8.l.l T5_4.r.l suffix5871 = some suffix5904 := by decide +kernel

private theorem ok_root_9_8_4_b1_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.l.r.v).add T3_9.l.r.v).add T4_8.l.l.v).add T5_4.r.r.v) T1_5.l.l T2_8.l.r T3_9.l.r T4_8.l.l T5_4.r.r suffix5904 = some suffix5937 := by decide +kernel

private theorem ok_root_9_8_4_b1_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.l.r.v).add T3_9.l.r.v).add T4_8.l.r.v).add T5_4.r.l.v) T1_5.l.l T2_8.l.r T3_9.l.r T4_8.l.r T5_4.r.l suffix5937 = some suffix5938 := by decide +kernel

private theorem ok_root_9_8_4_b1_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.l.r.v).add T3_9.l.r.v).add T4_8.l.r.v).add T5_4.r.r.v) T1_5.l.l T2_8.l.r T3_9.l.r T4_8.l.r T5_4.r.r suffix5938 = some suffix5971 := by decide +kernel

private theorem ok_root_9_8_4_b1_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.l.l.v).add T3_9.l.l.v).add T4_8.l.l.v).add T5_4.r.l.v) T1_5.l.r T2_8.l.l T3_9.l.l T4_8.l.l T5_4.r.l suffix5971 = some suffix6002 := by decide +kernel

private theorem ok_root_9_8_4_b1_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.l.l.v).add T3_9.l.l.v).add T4_8.l.l.v).add T5_4.r.r.v) T1_5.l.r T2_8.l.l T3_9.l.l T4_8.l.l T5_4.r.r suffix6002 = some suffix6035 := by decide +kernel

private theorem ok_root_9_8_4_b1_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.l.l.v).add T3_9.l.l.v).add T4_8.l.r.v).add T5_4.r.l.v) T1_5.l.r T2_8.l.l T3_9.l.l T4_8.l.r T5_4.r.l suffix6035 = some suffix6036 := by decide +kernel

private theorem ok_root_9_8_4_b1_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.l.l.v).add T3_9.l.l.v).add T4_8.l.r.v).add T5_4.r.r.v) T1_5.l.r T2_8.l.l T3_9.l.l T4_8.l.r T5_4.r.r suffix6036 = some suffix6037 := by decide +kernel

private theorem ok_root_9_8_4_b1_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.l.l.v).add T3_9.l.r.v).add T4_8.l.l.v).add T5_4.r.l.v) T1_5.l.r T2_8.l.l T3_9.l.r T4_8.l.l T5_4.r.l suffix6037 = some suffix6038 := by decide +kernel

private theorem ok_root_9_8_4_b1_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.l.l.v).add T3_9.l.r.v).add T4_8.l.l.v).add T5_4.r.r.v) T1_5.l.r T2_8.l.l T3_9.l.r T4_8.l.l T5_4.r.r suffix6038 = some suffix6071 := by decide +kernel

private theorem ok_root_9_8_4_b1_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.l.l.v).add T3_9.l.r.v).add T4_8.l.r.v).add T5_4.r.l.v) T1_5.l.r T2_8.l.l T3_9.l.r T4_8.l.r T5_4.r.l suffix6071 = some suffix6072 := by decide +kernel

private theorem ok_root_9_8_4_b1_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.l.l.v).add T3_9.l.r.v).add T4_8.l.r.v).add T5_4.r.r.v) T1_5.l.r T2_8.l.l T3_9.l.r T4_8.l.r T5_4.r.r suffix6072 = some suffix6104 := by decide +kernel

private theorem ok_root_9_8_4_b1_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.l.r.v).add T3_9.l.l.v).add T4_8.l.l.v).add T5_4.r.l.v) T1_5.l.r T2_8.l.r T3_9.l.l T4_8.l.l T5_4.r.l suffix6104 = some suffix6135 := by decide +kernel

private theorem ok_root_9_8_4_b1_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.l.r.v).add T3_9.l.l.v).add T4_8.l.l.v).add T5_4.r.r.v) T1_5.l.r T2_8.l.r T3_9.l.l T4_8.l.l T5_4.r.r suffix6135 = some suffix6168 := by decide +kernel

private theorem ok_root_9_8_4_b1_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.l.r.v).add T3_9.l.l.v).add T4_8.l.r.v).add T5_4.r.l.v) T1_5.l.r T2_8.l.r T3_9.l.l T4_8.l.r T5_4.r.l suffix6168 = some suffix6169 := by decide +kernel

private theorem ok_root_9_8_4_b1_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.l.r.v).add T3_9.l.l.v).add T4_8.l.r.v).add T5_4.r.r.v) T1_5.l.r T2_8.l.r T3_9.l.l T4_8.l.r T5_4.r.r suffix6169 = some suffix6202 := by decide +kernel

private theorem ok_root_9_8_4_b1_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.l.r.v).add T3_9.l.r.v).add T4_8.l.l.v).add T5_4.r.l.v) T1_5.l.r T2_8.l.r T3_9.l.r T4_8.l.l T5_4.r.l suffix6202 = some suffix6235 := by decide +kernel

private theorem ok_root_9_8_4_b1_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.l.r.v).add T3_9.l.r.v).add T4_8.l.l.v).add T5_4.r.r.v) T1_5.l.r T2_8.l.r T3_9.l.r T4_8.l.l T5_4.r.r suffix6235 = some suffix6268 := by decide +kernel

private theorem ok_root_9_8_4_b1_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.l.r.v).add T3_9.l.r.v).add T4_8.l.r.v).add T5_4.r.l.v) T1_5.l.r T2_8.l.r T3_9.l.r T4_8.l.r T5_4.r.l suffix6268 = some suffix6269 := by decide +kernel

private theorem ok_root_9_8_4_b1_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.l.r.v).add T3_9.l.r.v).add T4_8.l.r.v).add T5_4.r.r.v) T1_5.l.r T2_8.l.r T3_9.l.r T4_8.l.r T5_4.r.r suffix6269 = some suffix6302 := by decide +kernel

private theorem ok_root_9_8_4_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_8.l.v).add T3_9.l.v).add T4_8.l.v).add T5_4.r.v) T1_5.l T2_8.l T3_9.l T4_8.l T5_4.r suffix5570 = some suffix6302 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_5.l T2_8.l T3_9.l T4_8.l T5_4.r suffix5571 = some suffix6302
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5971)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5771)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5671)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5637)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5604)
            · exact ok_root_9_8_4_b1_b0
            · exact ok_root_9_8_4_b1_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5638)
            · exact ok_root_9_8_4_b1_b2
            · exact ok_root_9_8_4_b1_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5737)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5704)
            · exact ok_root_9_8_4_b1_b4
            · exact ok_root_9_8_4_b1_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5738)
            · exact ok_root_9_8_4_b1_b6
            · exact ok_root_9_8_4_b1_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5871)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5837)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5804)
            · exact ok_root_9_8_4_b1_b8
            · exact ok_root_9_8_4_b1_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5838)
            · exact ok_root_9_8_4_b1_b10
            · exact ok_root_9_8_4_b1_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5937)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5904)
            · exact ok_root_9_8_4_b1_b12
            · exact ok_root_9_8_4_b1_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5938)
            · exact ok_root_9_8_4_b1_b14
            · exact ok_root_9_8_4_b1_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6104)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6037)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6035)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6002)
            · exact ok_root_9_8_4_b1_b16
            · exact ok_root_9_8_4_b1_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6036)
            · exact ok_root_9_8_4_b1_b18
            · exact ok_root_9_8_4_b1_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6071)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6038)
            · exact ok_root_9_8_4_b1_b20
            · exact ok_root_9_8_4_b1_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6072)
            · exact ok_root_9_8_4_b1_b22
            · exact ok_root_9_8_4_b1_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6202)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6168)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6135)
            · exact ok_root_9_8_4_b1_b24
            · exact ok_root_9_8_4_b1_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6169)
            · exact ok_root_9_8_4_b1_b26
            · exact ok_root_9_8_4_b1_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6268)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6235)
            · exact ok_root_9_8_4_b1_b28
            · exact ok_root_9_8_4_b1_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6269)
            · exact ok_root_9_8_4_b1_b30
            · exact ok_root_9_8_4_b1_b31

private theorem ok_root_9_8_4_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_8.l.v).add T3_9.l.v).add T4_8.r.v).add T5_4.l.v) T1_5.l T2_8.l T3_9.l T4_8.r T5_4.l suffix6302 = some suffix6303 := by decide +kernel

private theorem ok_root_9_8_4_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_8.l.v).add T3_9.l.v).add T4_8.r.v).add T5_4.r.v) T1_5.l T2_8.l T3_9.l T4_8.r T5_4.r suffix6303 = some suffix6347 := by decide +kernel

private theorem ok_root_9_8_4_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_8.l.v).add T3_9.r.v).add T4_8.l.v).add T5_4.l.v) T1_5.l T2_8.l T3_9.r T4_8.l T5_4.l suffix6347 = some suffix6348 := by decide +kernel

private theorem ok_root_9_8_4_b5_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.l.l.v).add T3_9.r.l.v).add T4_8.l.l.v).add T5_4.r.l.v) T1_5.l.l T2_8.l.l T3_9.r.l T4_8.l.l T5_4.r.l suffix6349 = some suffix6350 := by decide +kernel

private theorem ok_root_9_8_4_b5_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.l.l.v).add T3_9.r.l.v).add T4_8.l.l.v).add T5_4.r.r.v) T1_5.l.l T2_8.l.l T3_9.r.l T4_8.l.l T5_4.r.r suffix6350 = some suffix6383 := by decide +kernel

private theorem ok_root_9_8_4_b5_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.l.l.v).add T3_9.r.l.v).add T4_8.l.r.v).add T5_4.r.l.v) T1_5.l.l T2_8.l.l T3_9.r.l T4_8.l.r T5_4.r.l suffix6383 = some suffix6384 := by decide +kernel

private theorem ok_root_9_8_4_b5_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.l.l.v).add T3_9.r.l.v).add T4_8.l.r.v).add T5_4.r.r.v) T1_5.l.l T2_8.l.l T3_9.r.l T4_8.l.r T5_4.r.r suffix6384 = some suffix6415 := by decide +kernel

private theorem ok_root_9_8_4_b5_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.l.l.v).add T3_9.r.r.v).add T4_8.l.l.v).add T5_4.r.l.v) T1_5.l.l T2_8.l.l T3_9.r.r T4_8.l.l T5_4.r.l suffix6415 = some suffix6416 := by decide +kernel

private theorem ok_root_9_8_4_b5_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.l.l.v).add T3_9.r.r.v).add T4_8.l.l.v).add T5_4.r.r.v) T1_5.l.l T2_8.l.l T3_9.r.r T4_8.l.l T5_4.r.r suffix6416 = some suffix6417 := by decide +kernel

private theorem ok_root_9_8_4_b5_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.l.l.v).add T3_9.r.r.v).add T4_8.l.r.v).add T5_4.r.l.v) T1_5.l.l T2_8.l.l T3_9.r.r T4_8.l.r T5_4.r.l suffix6417 = some suffix6417 := by decide +kernel

private theorem ok_root_9_8_4_b5_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.l.l.v).add T3_9.r.r.v).add T4_8.l.r.v).add T5_4.r.r.v) T1_5.l.l T2_8.l.l T3_9.r.r T4_8.l.r T5_4.r.r suffix6417 = some suffix6418 := by decide +kernel

private theorem ok_root_9_8_4_b5_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.l.r.v).add T3_9.r.l.v).add T4_8.l.l.v).add T5_4.r.l.v) T1_5.l.l T2_8.l.r T3_9.r.l T4_8.l.l T5_4.r.l suffix6418 = some suffix6419 := by decide +kernel

private theorem ok_root_9_8_4_b5_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.l.r.v).add T3_9.r.l.v).add T4_8.l.l.v).add T5_4.r.r.v) T1_5.l.l T2_8.l.r T3_9.r.l T4_8.l.l T5_4.r.r suffix6419 = some suffix6452 := by decide +kernel

private theorem ok_root_9_8_4_b5_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.l.r.v).add T3_9.r.l.v).add T4_8.l.r.v).add T5_4.r.l.v) T1_5.l.l T2_8.l.r T3_9.r.l T4_8.l.r T5_4.r.l suffix6452 = some suffix6453 := by decide +kernel

private theorem ok_root_9_8_4_b5_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.l.r.v).add T3_9.r.l.v).add T4_8.l.r.v).add T5_4.r.r.v) T1_5.l.l T2_8.l.r T3_9.r.l T4_8.l.r T5_4.r.r suffix6453 = some suffix6486 := by decide +kernel

private theorem ok_root_9_8_4_b5_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.l.r.v).add T3_9.r.r.v).add T4_8.l.l.v).add T5_4.r.l.v) T1_5.l.l T2_8.l.r T3_9.r.r T4_8.l.l T5_4.r.l suffix6486 = some suffix6487 := by decide +kernel

private theorem ok_root_9_8_4_b5_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.l.r.v).add T3_9.r.r.v).add T4_8.l.l.v).add T5_4.r.r.v) T1_5.l.l T2_8.l.r T3_9.r.r T4_8.l.l T5_4.r.r suffix6487 = some suffix6488 := by decide +kernel

private theorem ok_root_9_8_4_b5_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.l.r.v).add T3_9.r.r.v).add T4_8.l.r.v).add T5_4.r.l.v) T1_5.l.l T2_8.l.r T3_9.r.r T4_8.l.r T5_4.r.l suffix6488 = some suffix6489 := by decide +kernel

private theorem ok_root_9_8_4_b5_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.l.r.v).add T3_9.r.r.v).add T4_8.l.r.v).add T5_4.r.r.v) T1_5.l.l T2_8.l.r T3_9.r.r T4_8.l.r T5_4.r.r suffix6489 = some suffix6490 := by decide +kernel

private theorem ok_root_9_8_4_b5_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.l.l.v).add T3_9.r.l.v).add T4_8.l.l.v).add T5_4.r.l.v) T1_5.l.r T2_8.l.l T3_9.r.l T4_8.l.l T5_4.r.l suffix6490 = some suffix6491 := by decide +kernel

private theorem ok_root_9_8_4_b5_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.l.l.v).add T3_9.r.l.v).add T4_8.l.l.v).add T5_4.r.r.v) T1_5.l.r T2_8.l.l T3_9.r.l T4_8.l.l T5_4.r.r suffix6491 = some suffix6509 := by decide +kernel

private theorem ok_root_9_8_4_b5_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.l.l.v).add T3_9.r.l.v).add T4_8.l.r.v).add T5_4.r.l.v) T1_5.l.r T2_8.l.l T3_9.r.l T4_8.l.r T5_4.r.l suffix6509 = some suffix6510 := by decide +kernel

private theorem ok_root_9_8_4_b5_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.l.l.v).add T3_9.r.l.v).add T4_8.l.r.v).add T5_4.r.r.v) T1_5.l.r T2_8.l.l T3_9.r.l T4_8.l.r T5_4.r.r suffix6510 = some suffix6533 := by decide +kernel

private theorem ok_root_9_8_4_b5_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.l.l.v).add T3_9.r.r.v).add T4_8.l.l.v).add T5_4.r.l.v) T1_5.l.r T2_8.l.l T3_9.r.r T4_8.l.l T5_4.r.l suffix6533 = some suffix6533 := by decide +kernel

private theorem ok_root_9_8_4_b5_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.l.l.v).add T3_9.r.r.v).add T4_8.l.l.v).add T5_4.r.r.v) T1_5.l.r T2_8.l.l T3_9.r.r T4_8.l.l T5_4.r.r suffix6533 = some suffix6534 := by decide +kernel

private theorem ok_root_9_8_4_b5_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.l.l.v).add T3_9.r.r.v).add T4_8.l.r.v).add T5_4.r.l.v) T1_5.l.r T2_8.l.l T3_9.r.r T4_8.l.r T5_4.r.l suffix6534 = some suffix6534 := by decide +kernel

private theorem ok_root_9_8_4_b5_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.l.l.v).add T3_9.r.r.v).add T4_8.l.r.v).add T5_4.r.r.v) T1_5.l.r T2_8.l.l T3_9.r.r T4_8.l.r T5_4.r.r suffix6534 = some suffix6535 := by decide +kernel

private theorem ok_root_9_8_4_b5_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.l.r.v).add T3_9.r.l.v).add T4_8.l.l.v).add T5_4.r.l.v) T1_5.l.r T2_8.l.r T3_9.r.l T4_8.l.l T5_4.r.l suffix6535 = some suffix6536 := by decide +kernel

private theorem ok_root_9_8_4_b5_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.l.r.v).add T3_9.r.l.v).add T4_8.l.l.v).add T5_4.r.r.v) T1_5.l.r T2_8.l.r T3_9.r.l T4_8.l.l T5_4.r.r suffix6536 = some suffix6568 := by decide +kernel

private theorem ok_root_9_8_4_b5_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.l.r.v).add T3_9.r.l.v).add T4_8.l.r.v).add T5_4.r.l.v) T1_5.l.r T2_8.l.r T3_9.r.l T4_8.l.r T5_4.r.l suffix6568 = some suffix6569 := by decide +kernel

private theorem ok_root_9_8_4_b5_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.l.r.v).add T3_9.r.l.v).add T4_8.l.r.v).add T5_4.r.r.v) T1_5.l.r T2_8.l.r T3_9.r.l T4_8.l.r T5_4.r.r suffix6569 = some suffix6602 := by decide +kernel

private theorem ok_root_9_8_4_b5_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.l.r.v).add T3_9.r.r.v).add T4_8.l.l.v).add T5_4.r.l.v) T1_5.l.r T2_8.l.r T3_9.r.r T4_8.l.l T5_4.r.l suffix6602 = some suffix6603 := by decide +kernel

private theorem ok_root_9_8_4_b5_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.l.r.v).add T3_9.r.r.v).add T4_8.l.l.v).add T5_4.r.r.v) T1_5.l.r T2_8.l.r T3_9.r.r T4_8.l.l T5_4.r.r suffix6603 = some suffix6604 := by decide +kernel

private theorem ok_root_9_8_4_b5_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.l.r.v).add T3_9.r.r.v).add T4_8.l.r.v).add T5_4.r.l.v) T1_5.l.r T2_8.l.r T3_9.r.r T4_8.l.r T5_4.r.l suffix6604 = some suffix6605 := by decide +kernel

private theorem ok_root_9_8_4_b5_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.l.r.v).add T3_9.r.r.v).add T4_8.l.r.v).add T5_4.r.r.v) T1_5.l.r T2_8.l.r T3_9.r.r T4_8.l.r T5_4.r.r suffix6605 = some suffix6606 := by decide +kernel

private theorem ok_root_9_8_4_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_8.l.v).add T3_9.r.v).add T4_8.l.v).add T5_4.r.v) T1_5.l T2_8.l T3_9.r T4_8.l T5_4.r suffix6348 = some suffix6606 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_5.l T2_8.l T3_9.r T4_8.l T5_4.r suffix6349 = some suffix6606
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6490)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6418)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6415)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6383)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6350)
            · exact ok_root_9_8_4_b5_b0
            · exact ok_root_9_8_4_b5_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6384)
            · exact ok_root_9_8_4_b5_b2
            · exact ok_root_9_8_4_b5_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6417)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6416)
            · exact ok_root_9_8_4_b5_b4
            · exact ok_root_9_8_4_b5_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6417)
            · exact ok_root_9_8_4_b5_b6
            · exact ok_root_9_8_4_b5_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6486)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6452)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6419)
            · exact ok_root_9_8_4_b5_b8
            · exact ok_root_9_8_4_b5_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6453)
            · exact ok_root_9_8_4_b5_b10
            · exact ok_root_9_8_4_b5_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6488)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6487)
            · exact ok_root_9_8_4_b5_b12
            · exact ok_root_9_8_4_b5_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6489)
            · exact ok_root_9_8_4_b5_b14
            · exact ok_root_9_8_4_b5_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6535)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6533)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6509)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6491)
            · exact ok_root_9_8_4_b5_b16
            · exact ok_root_9_8_4_b5_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6510)
            · exact ok_root_9_8_4_b5_b18
            · exact ok_root_9_8_4_b5_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6534)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6533)
            · exact ok_root_9_8_4_b5_b20
            · exact ok_root_9_8_4_b5_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6534)
            · exact ok_root_9_8_4_b5_b22
            · exact ok_root_9_8_4_b5_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6602)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6568)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6536)
            · exact ok_root_9_8_4_b5_b24
            · exact ok_root_9_8_4_b5_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6569)
            · exact ok_root_9_8_4_b5_b26
            · exact ok_root_9_8_4_b5_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6604)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6603)
            · exact ok_root_9_8_4_b5_b28
            · exact ok_root_9_8_4_b5_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6605)
            · exact ok_root_9_8_4_b5_b30
            · exact ok_root_9_8_4_b5_b31

private theorem ok_root_9_8_4_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_8.l.v).add T3_9.r.v).add T4_8.r.v).add T5_4.l.v) T1_5.l T2_8.l T3_9.r T4_8.r T5_4.l suffix6606 = some suffix6606 := by decide +kernel

private theorem ok_root_9_8_4_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_8.l.v).add T3_9.r.v).add T4_8.r.v).add T5_4.r.v) T1_5.l T2_8.l T3_9.r T4_8.r T5_4.r suffix6606 = some suffix6623 := by decide +kernel

private theorem ok_root_9_8_4_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_8.r.v).add T3_9.l.v).add T4_8.l.v).add T5_4.l.v) T1_5.l T2_8.r T3_9.l T4_8.l T5_4.l suffix6623 = some suffix6624 := by decide +kernel

private theorem ok_root_9_8_4_b9_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.r.l.v).add T3_9.l.l.v).add T4_8.l.l.v).add T5_4.r.l.v) T1_5.l.l T2_8.r.l T3_9.l.l T4_8.l.l T5_4.r.l suffix6625 = some suffix6642 := by decide +kernel

private theorem ok_root_9_8_4_b9_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.r.l.v).add T3_9.l.l.v).add T4_8.l.l.v).add T5_4.r.r.v) T1_5.l.l T2_8.r.l T3_9.l.l T4_8.l.l T5_4.r.r suffix6642 = some suffix6674 := by decide +kernel

private theorem ok_root_9_8_4_b9_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.r.l.v).add T3_9.l.l.v).add T4_8.l.r.v).add T5_4.r.l.v) T1_5.l.l T2_8.r.l T3_9.l.l T4_8.l.r T5_4.r.l suffix6674 = some suffix6675 := by decide +kernel

private theorem ok_root_9_8_4_b9_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.r.l.v).add T3_9.l.l.v).add T4_8.l.r.v).add T5_4.r.r.v) T1_5.l.l T2_8.r.l T3_9.l.l T4_8.l.r T5_4.r.r suffix6675 = some suffix6695 := by decide +kernel

private theorem ok_root_9_8_4_b9_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.r.l.v).add T3_9.l.r.v).add T4_8.l.l.v).add T5_4.r.l.v) T1_5.l.l T2_8.r.l T3_9.l.r T4_8.l.l T5_4.r.l suffix6695 = some suffix6718 := by decide +kernel

private theorem ok_root_9_8_4_b9_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.r.l.v).add T3_9.l.r.v).add T4_8.l.l.v).add T5_4.r.r.v) T1_5.l.l T2_8.r.l T3_9.l.r T4_8.l.l T5_4.r.r suffix6718 = some suffix6751 := by decide +kernel

private theorem ok_root_9_8_4_b9_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.r.l.v).add T3_9.l.r.v).add T4_8.l.r.v).add T5_4.r.l.v) T1_5.l.l T2_8.r.l T3_9.l.r T4_8.l.r T5_4.r.l suffix6751 = some suffix6752 := by decide +kernel

private theorem ok_root_9_8_4_b9_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.r.l.v).add T3_9.l.r.v).add T4_8.l.r.v).add T5_4.r.r.v) T1_5.l.l T2_8.r.l T3_9.l.r T4_8.l.r T5_4.r.r suffix6752 = some suffix6784 := by decide +kernel

private theorem ok_root_9_8_4_b9_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.r.r.v).add T3_9.l.l.v).add T4_8.l.l.v).add T5_4.r.l.v) T1_5.l.l T2_8.r.r T3_9.l.l T4_8.l.l T5_4.r.l suffix6784 = some suffix6785 := by decide +kernel

private theorem ok_root_9_8_4_b9_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.r.r.v).add T3_9.l.l.v).add T4_8.l.l.v).add T5_4.r.r.v) T1_5.l.l T2_8.r.r T3_9.l.l T4_8.l.l T5_4.r.r suffix6785 = some suffix6786 := by decide +kernel

private theorem ok_root_9_8_4_b9_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.r.r.v).add T3_9.l.l.v).add T4_8.l.r.v).add T5_4.r.l.v) T1_5.l.l T2_8.r.r T3_9.l.l T4_8.l.r T5_4.r.l suffix6786 = some suffix6786 := by decide +kernel

private theorem ok_root_9_8_4_b9_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.r.r.v).add T3_9.l.l.v).add T4_8.l.r.v).add T5_4.r.r.v) T1_5.l.l T2_8.r.r T3_9.l.l T4_8.l.r T5_4.r.r suffix6786 = some suffix6787 := by decide +kernel

private theorem ok_root_9_8_4_b9_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.r.r.v).add T3_9.l.r.v).add T4_8.l.l.v).add T5_4.r.l.v) T1_5.l.l T2_8.r.r T3_9.l.r T4_8.l.l T5_4.r.l suffix6787 = some suffix6788 := by decide +kernel

private theorem ok_root_9_8_4_b9_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.r.r.v).add T3_9.l.r.v).add T4_8.l.l.v).add T5_4.r.r.v) T1_5.l.l T2_8.r.r T3_9.l.r T4_8.l.l T5_4.r.r suffix6788 = some suffix6801 := by decide +kernel

private theorem ok_root_9_8_4_b9_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.r.r.v).add T3_9.l.r.v).add T4_8.l.r.v).add T5_4.r.l.v) T1_5.l.l T2_8.r.r T3_9.l.r T4_8.l.r T5_4.r.l suffix6801 = some suffix6802 := by decide +kernel

private theorem ok_root_9_8_4_b9_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.r.r.v).add T3_9.l.r.v).add T4_8.l.r.v).add T5_4.r.r.v) T1_5.l.l T2_8.r.r T3_9.l.r T4_8.l.r T5_4.r.r suffix6802 = some suffix6803 := by decide +kernel

private theorem ok_root_9_8_4_b9_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.r.l.v).add T3_9.l.l.v).add T4_8.l.l.v).add T5_4.r.l.v) T1_5.l.r T2_8.r.l T3_9.l.l T4_8.l.l T5_4.r.l suffix6803 = some suffix6822 := by decide +kernel

private theorem ok_root_9_8_4_b9_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.r.l.v).add T3_9.l.l.v).add T4_8.l.l.v).add T5_4.r.r.v) T1_5.l.r T2_8.r.l T3_9.l.l T4_8.l.l T5_4.r.r suffix6822 = some suffix6855 := by decide +kernel

private theorem ok_root_9_8_4_b9_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.r.l.v).add T3_9.l.l.v).add T4_8.l.r.v).add T5_4.r.l.v) T1_5.l.r T2_8.r.l T3_9.l.l T4_8.l.r T5_4.r.l suffix6855 = some suffix6856 := by decide +kernel

private theorem ok_root_9_8_4_b9_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.r.l.v).add T3_9.l.l.v).add T4_8.l.r.v).add T5_4.r.r.v) T1_5.l.r T2_8.r.l T3_9.l.l T4_8.l.r T5_4.r.r suffix6856 = some suffix6857 := by decide +kernel

private theorem ok_root_9_8_4_b9_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.r.l.v).add T3_9.l.r.v).add T4_8.l.l.v).add T5_4.r.l.v) T1_5.l.r T2_8.r.l T3_9.l.r T4_8.l.l T5_4.r.l suffix6857 = some suffix6885 := by decide +kernel

private theorem ok_root_9_8_4_b9_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.r.l.v).add T3_9.l.r.v).add T4_8.l.l.v).add T5_4.r.r.v) T1_5.l.r T2_8.r.l T3_9.l.r T4_8.l.l T5_4.r.r suffix6885 = some suffix6918 := by decide +kernel

private theorem ok_root_9_8_4_b9_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.r.l.v).add T3_9.l.r.v).add T4_8.l.r.v).add T5_4.r.l.v) T1_5.l.r T2_8.r.l T3_9.l.r T4_8.l.r T5_4.r.l suffix6918 = some suffix6919 := by decide +kernel

private theorem ok_root_9_8_4_b9_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.r.l.v).add T3_9.l.r.v).add T4_8.l.r.v).add T5_4.r.r.v) T1_5.l.r T2_8.r.l T3_9.l.r T4_8.l.r T5_4.r.r suffix6919 = some suffix6952 := by decide +kernel

private theorem ok_root_9_8_4_b9_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.r.r.v).add T3_9.l.l.v).add T4_8.l.l.v).add T5_4.r.l.v) T1_5.l.r T2_8.r.r T3_9.l.l T4_8.l.l T5_4.r.l suffix6952 = some suffix6953 := by decide +kernel

private theorem ok_root_9_8_4_b9_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.r.r.v).add T3_9.l.l.v).add T4_8.l.l.v).add T5_4.r.r.v) T1_5.l.r T2_8.r.r T3_9.l.l T4_8.l.l T5_4.r.r suffix6953 = some suffix6960 := by decide +kernel

private theorem ok_root_9_8_4_b9_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.r.r.v).add T3_9.l.l.v).add T4_8.l.r.v).add T5_4.r.l.v) T1_5.l.r T2_8.r.r T3_9.l.l T4_8.l.r T5_4.r.l suffix6960 = some suffix6960 := by decide +kernel

private theorem ok_root_9_8_4_b9_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.r.r.v).add T3_9.l.l.v).add T4_8.l.r.v).add T5_4.r.r.v) T1_5.l.r T2_8.r.r T3_9.l.l T4_8.l.r T5_4.r.r suffix6960 = some suffix6961 := by decide +kernel

private theorem ok_root_9_8_4_b9_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.r.r.v).add T3_9.l.r.v).add T4_8.l.l.v).add T5_4.r.l.v) T1_5.l.r T2_8.r.r T3_9.l.r T4_8.l.l T5_4.r.l suffix6961 = some suffix6962 := by decide +kernel

private theorem ok_root_9_8_4_b9_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.r.r.v).add T3_9.l.r.v).add T4_8.l.l.v).add T5_4.r.r.v) T1_5.l.r T2_8.r.r T3_9.l.r T4_8.l.l T5_4.r.r suffix6962 = some suffix6982 := by decide +kernel

private theorem ok_root_9_8_4_b9_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.r.r.v).add T3_9.l.r.v).add T4_8.l.r.v).add T5_4.r.l.v) T1_5.l.r T2_8.r.r T3_9.l.r T4_8.l.r T5_4.r.l suffix6982 = some suffix6983 := by decide +kernel

private theorem ok_root_9_8_4_b9_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.r.r.v).add T3_9.l.r.v).add T4_8.l.r.v).add T5_4.r.r.v) T1_5.l.r T2_8.r.r T3_9.l.r T4_8.l.r T5_4.r.r suffix6983 = some suffix7000 := by decide +kernel

private theorem ok_root_9_8_4_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_8.r.v).add T3_9.l.v).add T4_8.l.v).add T5_4.r.v) T1_5.l T2_8.r T3_9.l T4_8.l T5_4.r suffix6624 = some suffix7000 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_5.l T2_8.r T3_9.l T4_8.l T5_4.r suffix6625 = some suffix7000
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6803)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6784)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6695)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6674)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6642)
            · exact ok_root_9_8_4_b9_b0
            · exact ok_root_9_8_4_b9_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6675)
            · exact ok_root_9_8_4_b9_b2
            · exact ok_root_9_8_4_b9_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6751)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6718)
            · exact ok_root_9_8_4_b9_b4
            · exact ok_root_9_8_4_b9_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6752)
            · exact ok_root_9_8_4_b9_b6
            · exact ok_root_9_8_4_b9_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6787)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6786)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6785)
            · exact ok_root_9_8_4_b9_b8
            · exact ok_root_9_8_4_b9_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6786)
            · exact ok_root_9_8_4_b9_b10
            · exact ok_root_9_8_4_b9_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6801)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6788)
            · exact ok_root_9_8_4_b9_b12
            · exact ok_root_9_8_4_b9_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6802)
            · exact ok_root_9_8_4_b9_b14
            · exact ok_root_9_8_4_b9_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6952)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6857)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6855)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6822)
            · exact ok_root_9_8_4_b9_b16
            · exact ok_root_9_8_4_b9_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6856)
            · exact ok_root_9_8_4_b9_b18
            · exact ok_root_9_8_4_b9_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6918)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6885)
            · exact ok_root_9_8_4_b9_b20
            · exact ok_root_9_8_4_b9_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6919)
            · exact ok_root_9_8_4_b9_b22
            · exact ok_root_9_8_4_b9_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6961)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6960)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6953)
            · exact ok_root_9_8_4_b9_b24
            · exact ok_root_9_8_4_b9_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6960)
            · exact ok_root_9_8_4_b9_b26
            · exact ok_root_9_8_4_b9_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6982)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6962)
            · exact ok_root_9_8_4_b9_b28
            · exact ok_root_9_8_4_b9_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6983)
            · exact ok_root_9_8_4_b9_b30
            · exact ok_root_9_8_4_b9_b31

private theorem ok_root_9_8_4_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_8.r.v).add T3_9.l.v).add T4_8.r.v).add T5_4.l.v) T1_5.l T2_8.r T3_9.l T4_8.r T5_4.l suffix7000 = some suffix7000 := by decide +kernel

private theorem ok_root_9_8_4_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_8.r.v).add T3_9.l.v).add T4_8.r.v).add T5_4.r.v) T1_5.l T2_8.r T3_9.l T4_8.r T5_4.r suffix7000 = some suffix7011 := by decide +kernel

private theorem ok_root_9_8_4_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_8.r.v).add T3_9.r.v).add T4_8.l.v).add T5_4.l.v) T1_5.l T2_8.r T3_9.r T4_8.l T5_4.l suffix7011 = some suffix7012 := by decide +kernel

private theorem ok_root_9_8_4_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_8.r.v).add T3_9.r.v).add T4_8.l.v).add T5_4.r.v) T1_5.l T2_8.r T3_9.r T4_8.l T5_4.r suffix7012 = some suffix7234 := by decide +kernel

private theorem ok_root_9_8_4_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_8.r.v).add T3_9.r.v).add T4_8.r.v).add T5_4.l.v) T1_5.l T2_8.r T3_9.r T4_8.r T5_4.l suffix7234 = some suffix7235 := by decide +kernel

private theorem ok_root_9_8_4_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_8.r.v).add T3_9.r.v).add T4_8.r.v).add T5_4.r.v) T1_5.l T2_8.r T3_9.r T4_8.r T5_4.r suffix7235 = some suffix7254 := by decide +kernel

private theorem ok_root_9_8_4_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_8.l.v).add T3_9.l.v).add T4_8.l.v).add T5_4.l.v) T1_5.r T2_8.l T3_9.l T4_8.l T5_4.l suffix7254 = some suffix7255 := by decide +kernel

private theorem ok_root_9_8_4_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_8.l.v).add T3_9.l.v).add T4_8.l.v).add T5_4.r.v) T1_5.r T2_8.l T3_9.l T4_8.l T5_4.r suffix7255 = some suffix7343 := by decide +kernel

private theorem ok_root_9_8_4_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_8.l.v).add T3_9.l.v).add T4_8.r.v).add T5_4.l.v) T1_5.r T2_8.l T3_9.l T4_8.r T5_4.l suffix7343 = some suffix7343 := by decide +kernel

private theorem ok_root_9_8_4_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_8.l.v).add T3_9.l.v).add T4_8.r.v).add T5_4.r.v) T1_5.r T2_8.l T3_9.l T4_8.r T5_4.r suffix7343 = some suffix7344 := by decide +kernel

private theorem ok_root_9_8_4_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_8.l.v).add T3_9.r.v).add T4_8.l.v).add T5_4.l.v) T1_5.r T2_8.l T3_9.r T4_8.l T5_4.l suffix7344 = some suffix7345 := by decide +kernel

private theorem ok_root_9_8_4_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_8.l.v).add T3_9.r.v).add T4_8.l.v).add T5_4.r.v) T1_5.r T2_8.l T3_9.r T4_8.l T5_4.r suffix7345 = some suffix7367 := by decide +kernel

private theorem ok_root_9_8_4_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_8.l.v).add T3_9.r.v).add T4_8.r.v).add T5_4.l.v) T1_5.r T2_8.l T3_9.r T4_8.r T5_4.l suffix7367 = some suffix7367 := by decide +kernel

private theorem ok_root_9_8_4_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_8.l.v).add T3_9.r.v).add T4_8.r.v).add T5_4.r.v) T1_5.r T2_8.l T3_9.r T4_8.r T5_4.r suffix7367 = some suffix7371 := by decide +kernel

private theorem ok_root_9_8_4_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_8.r.v).add T3_9.l.v).add T4_8.l.v).add T5_4.l.v) T1_5.r T2_8.r T3_9.l T4_8.l T5_4.l suffix7371 = some suffix7372 := by decide +kernel

private theorem ok_root_9_8_4_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_8.r.v).add T3_9.l.v).add T4_8.l.v).add T5_4.r.v) T1_5.r T2_8.r T3_9.l T4_8.l T5_4.r suffix7372 = some suffix7490 := by decide +kernel

private theorem ok_root_9_8_4_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_8.r.v).add T3_9.l.v).add T4_8.r.v).add T5_4.l.v) T1_5.r T2_8.r T3_9.l T4_8.r T5_4.l suffix7490 = some suffix7490 := by decide +kernel

private theorem ok_root_9_8_4_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_8.r.v).add T3_9.l.v).add T4_8.r.v).add T5_4.r.v) T1_5.r T2_8.r T3_9.l T4_8.r T5_4.r suffix7490 = some suffix7491 := by decide +kernel

private theorem ok_root_9_8_4_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_8.r.v).add T3_9.r.v).add T4_8.l.v).add T5_4.l.v) T1_5.r T2_8.r T3_9.r T4_8.l T5_4.l suffix7491 = some suffix7492 := by decide +kernel

private theorem ok_root_9_8_4_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_8.r.v).add T3_9.r.v).add T4_8.l.v).add T5_4.r.v) T1_5.r T2_8.r T3_9.r T4_8.l T5_4.r suffix7492 = some suffix7587 := by decide +kernel

private theorem ok_root_9_8_4_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_8.r.v).add T3_9.r.v).add T4_8.r.v).add T5_4.l.v) T1_5.r T2_8.r T3_9.r T4_8.r T5_4.l suffix7587 = some suffix7588 := by decide +kernel

private theorem ok_root_9_8_4_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_8.r.v).add T3_9.r.v).add T4_8.r.v).add T5_4.r.v) T1_5.r T2_8.r T3_9.r T4_8.r T5_4.r suffix7588 = some suffix7601 := by decide +kernel

private theorem ok_root_9_8_4 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_5.v).add T2_8.v).add T3_9.v).add T4_8.v).add T5_4.v) T1_5 T2_8 T3_9 T4_8 T5_4 suffix5568 = some suffix7601 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_5 T2_8 T3_9 T4_8 T5_4 suffix5569 = some suffix7601
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7254)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6623)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6347)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6302)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5570)
            · exact ok_root_9_8_4_b0
            · exact ok_root_9_8_4_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6303)
            · exact ok_root_9_8_4_b2
            · exact ok_root_9_8_4_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6606)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6348)
            · exact ok_root_9_8_4_b4
            · exact ok_root_9_8_4_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6606)
            · exact ok_root_9_8_4_b6
            · exact ok_root_9_8_4_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7011)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7000)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6624)
            · exact ok_root_9_8_4_b8
            · exact ok_root_9_8_4_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7000)
            · exact ok_root_9_8_4_b10
            · exact ok_root_9_8_4_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7234)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7012)
            · exact ok_root_9_8_4_b12
            · exact ok_root_9_8_4_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7235)
            · exact ok_root_9_8_4_b14
            · exact ok_root_9_8_4_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7371)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7344)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7343)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7255)
            · exact ok_root_9_8_4_b16
            · exact ok_root_9_8_4_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7343)
            · exact ok_root_9_8_4_b18
            · exact ok_root_9_8_4_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7367)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7345)
            · exact ok_root_9_8_4_b20
            · exact ok_root_9_8_4_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7367)
            · exact ok_root_9_8_4_b22
            · exact ok_root_9_8_4_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7491)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7490)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7372)
            · exact ok_root_9_8_4_b24
            · exact ok_root_9_8_4_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7490)
            · exact ok_root_9_8_4_b26
            · exact ok_root_9_8_4_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7587)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7492)
            · exact ok_root_9_8_4_b28
            · exact ok_root_9_8_4_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7588)
            · exact ok_root_9_8_4_b30
            · exact ok_root_9_8_4_b31

private theorem ok_root_9_8_5_b0_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.l.l.v).add T3_9.l.l.v).add T4_8.l.l.v).add T5_5.l.l.v) T1_5.l.l T2_8.l.l T3_9.l.l T4_8.l.l T5_5.l.l suffix7603 = some suffix7636 := by decide +kernel

private theorem ok_root_9_8_5_b0_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.l.l.v).add T3_9.l.l.v).add T4_8.l.l.v).add T5_5.l.r.v) T1_5.l.l T2_8.l.l T3_9.l.l T4_8.l.l T5_5.l.r suffix7636 = some suffix7669 := by decide +kernel

private theorem ok_root_9_8_5_b0_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.l.l.v).add T3_9.l.l.v).add T4_8.l.r.v).add T5_5.l.l.v) T1_5.l.l T2_8.l.l T3_9.l.l T4_8.l.r T5_5.l.l suffix7669 = some suffix7702 := by decide +kernel

private theorem ok_root_9_8_5_b0_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.l.l.v).add T3_9.l.l.v).add T4_8.l.r.v).add T5_5.l.r.v) T1_5.l.l T2_8.l.l T3_9.l.l T4_8.l.r T5_5.l.r suffix7702 = some suffix7735 := by decide +kernel

private theorem ok_root_9_8_5_b0_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.l.l.v).add T3_9.l.r.v).add T4_8.l.l.v).add T5_5.l.l.v) T1_5.l.l T2_8.l.l T3_9.l.r T4_8.l.l T5_5.l.l suffix7735 = some suffix7768 := by decide +kernel

private theorem ok_root_9_8_5_b0_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.l.l.v).add T3_9.l.r.v).add T4_8.l.l.v).add T5_5.l.r.v) T1_5.l.l T2_8.l.l T3_9.l.r T4_8.l.l T5_5.l.r suffix7768 = some suffix7801 := by decide +kernel

private theorem ok_root_9_8_5_b0_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.l.l.v).add T3_9.l.r.v).add T4_8.l.r.v).add T5_5.l.l.v) T1_5.l.l T2_8.l.l T3_9.l.r T4_8.l.r T5_5.l.l suffix7801 = some suffix7834 := by decide +kernel

private theorem ok_root_9_8_5_b0_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.l.l.v).add T3_9.l.r.v).add T4_8.l.r.v).add T5_5.l.r.v) T1_5.l.l T2_8.l.l T3_9.l.r T4_8.l.r T5_5.l.r suffix7834 = some suffix7867 := by decide +kernel

private theorem ok_root_9_8_5_b0_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.l.r.v).add T3_9.l.l.v).add T4_8.l.l.v).add T5_5.l.l.v) T1_5.l.l T2_8.l.r T3_9.l.l T4_8.l.l T5_5.l.l suffix7867 = some suffix7900 := by decide +kernel

private theorem ok_root_9_8_5_b0_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.l.r.v).add T3_9.l.l.v).add T4_8.l.l.v).add T5_5.l.r.v) T1_5.l.l T2_8.l.r T3_9.l.l T4_8.l.l T5_5.l.r suffix7900 = some suffix7933 := by decide +kernel

private theorem ok_root_9_8_5_b0_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.l.r.v).add T3_9.l.l.v).add T4_8.l.r.v).add T5_5.l.l.v) T1_5.l.l T2_8.l.r T3_9.l.l T4_8.l.r T5_5.l.l suffix7933 = some suffix7966 := by decide +kernel

private theorem ok_root_9_8_5_b0_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.l.r.v).add T3_9.l.l.v).add T4_8.l.r.v).add T5_5.l.r.v) T1_5.l.l T2_8.l.r T3_9.l.l T4_8.l.r T5_5.l.r suffix7966 = some suffix7999 := by decide +kernel

private theorem ok_root_9_8_5_b0_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.l.r.v).add T3_9.l.r.v).add T4_8.l.l.v).add T5_5.l.l.v) T1_5.l.l T2_8.l.r T3_9.l.r T4_8.l.l T5_5.l.l suffix7999 = some suffix8032 := by decide +kernel

private theorem ok_root_9_8_5_b0_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.l.r.v).add T3_9.l.r.v).add T4_8.l.l.v).add T5_5.l.r.v) T1_5.l.l T2_8.l.r T3_9.l.r T4_8.l.l T5_5.l.r suffix8032 = some suffix8065 := by decide +kernel

private theorem ok_root_9_8_5_b0_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.l.r.v).add T3_9.l.r.v).add T4_8.l.r.v).add T5_5.l.l.v) T1_5.l.l T2_8.l.r T3_9.l.r T4_8.l.r T5_5.l.l suffix8065 = some suffix8098 := by decide +kernel

private theorem ok_root_9_8_5_b0_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.l.r.v).add T3_9.l.r.v).add T4_8.l.r.v).add T5_5.l.r.v) T1_5.l.l T2_8.l.r T3_9.l.r T4_8.l.r T5_5.l.r suffix8098 = some suffix8131 := by decide +kernel

private theorem ok_root_9_8_5_b0_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.l.l.v).add T3_9.l.l.v).add T4_8.l.l.v).add T5_5.l.l.v) T1_5.l.r T2_8.l.l T3_9.l.l T4_8.l.l T5_5.l.l suffix8131 = some suffix8164 := by decide +kernel

private theorem ok_root_9_8_5_b0_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.l.l.v).add T3_9.l.l.v).add T4_8.l.l.v).add T5_5.l.r.v) T1_5.l.r T2_8.l.l T3_9.l.l T4_8.l.l T5_5.l.r suffix8164 = some suffix8165 := by decide +kernel

private theorem ok_root_9_8_5_b0_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.l.l.v).add T3_9.l.l.v).add T4_8.l.r.v).add T5_5.l.l.v) T1_5.l.r T2_8.l.l T3_9.l.l T4_8.l.r T5_5.l.l suffix8165 = some suffix8198 := by decide +kernel

private theorem ok_root_9_8_5_b0_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.l.l.v).add T3_9.l.l.v).add T4_8.l.r.v).add T5_5.l.r.v) T1_5.l.r T2_8.l.l T3_9.l.l T4_8.l.r T5_5.l.r suffix8198 = some suffix8199 := by decide +kernel

private theorem ok_root_9_8_5_b0_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.l.l.v).add T3_9.l.r.v).add T4_8.l.l.v).add T5_5.l.l.v) T1_5.l.r T2_8.l.l T3_9.l.r T4_8.l.l T5_5.l.l suffix8199 = some suffix8232 := by decide +kernel

private theorem ok_root_9_8_5_b0_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.l.l.v).add T3_9.l.r.v).add T4_8.l.l.v).add T5_5.l.r.v) T1_5.l.r T2_8.l.l T3_9.l.r T4_8.l.l T5_5.l.r suffix8232 = some suffix8233 := by decide +kernel

private theorem ok_root_9_8_5_b0_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.l.l.v).add T3_9.l.r.v).add T4_8.l.r.v).add T5_5.l.l.v) T1_5.l.r T2_8.l.l T3_9.l.r T4_8.l.r T5_5.l.l suffix8233 = some suffix8266 := by decide +kernel

private theorem ok_root_9_8_5_b0_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.l.l.v).add T3_9.l.r.v).add T4_8.l.r.v).add T5_5.l.r.v) T1_5.l.r T2_8.l.l T3_9.l.r T4_8.l.r T5_5.l.r suffix8266 = some suffix8267 := by decide +kernel

private theorem ok_root_9_8_5_b0_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.l.r.v).add T3_9.l.l.v).add T4_8.l.l.v).add T5_5.l.l.v) T1_5.l.r T2_8.l.r T3_9.l.l T4_8.l.l T5_5.l.l suffix8267 = some suffix8300 := by decide +kernel

private theorem ok_root_9_8_5_b0_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.l.r.v).add T3_9.l.l.v).add T4_8.l.l.v).add T5_5.l.r.v) T1_5.l.r T2_8.l.r T3_9.l.l T4_8.l.l T5_5.l.r suffix8300 = some suffix8301 := by decide +kernel

private theorem ok_root_9_8_5_b0_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.l.r.v).add T3_9.l.l.v).add T4_8.l.r.v).add T5_5.l.l.v) T1_5.l.r T2_8.l.r T3_9.l.l T4_8.l.r T5_5.l.l suffix8301 = some suffix8334 := by decide +kernel

private theorem ok_root_9_8_5_b0_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.l.r.v).add T3_9.l.l.v).add T4_8.l.r.v).add T5_5.l.r.v) T1_5.l.r T2_8.l.r T3_9.l.l T4_8.l.r T5_5.l.r suffix8334 = some suffix8335 := by decide +kernel

private theorem ok_root_9_8_5_b0_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.l.r.v).add T3_9.l.r.v).add T4_8.l.l.v).add T5_5.l.l.v) T1_5.l.r T2_8.l.r T3_9.l.r T4_8.l.l T5_5.l.l suffix8335 = some suffix8368 := by decide +kernel

private theorem ok_root_9_8_5_b0_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.l.r.v).add T3_9.l.r.v).add T4_8.l.l.v).add T5_5.l.r.v) T1_5.l.r T2_8.l.r T3_9.l.r T4_8.l.l T5_5.l.r suffix8368 = some suffix8369 := by decide +kernel

private theorem ok_root_9_8_5_b0_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.l.r.v).add T3_9.l.r.v).add T4_8.l.r.v).add T5_5.l.l.v) T1_5.l.r T2_8.l.r T3_9.l.r T4_8.l.r T5_5.l.l suffix8369 = some suffix8402 := by decide +kernel

private theorem ok_root_9_8_5_b0_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.l.r.v).add T3_9.l.r.v).add T4_8.l.r.v).add T5_5.l.r.v) T1_5.l.r T2_8.l.r T3_9.l.r T4_8.l.r T5_5.l.r suffix8402 = some suffix8435 := by decide +kernel

private theorem ok_root_9_8_5_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_8.l.v).add T3_9.l.v).add T4_8.l.v).add T5_5.l.v) T1_5.l T2_8.l T3_9.l T4_8.l T5_5.l suffix7602 = some suffix8435 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_5.l T2_8.l T3_9.l T4_8.l T5_5.l suffix7603 = some suffix8435
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8131)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7867)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7735)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7669)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7636)
            · exact ok_root_9_8_5_b0_b0
            · exact ok_root_9_8_5_b0_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7702)
            · exact ok_root_9_8_5_b0_b2
            · exact ok_root_9_8_5_b0_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7801)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7768)
            · exact ok_root_9_8_5_b0_b4
            · exact ok_root_9_8_5_b0_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7834)
            · exact ok_root_9_8_5_b0_b6
            · exact ok_root_9_8_5_b0_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7999)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7933)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7900)
            · exact ok_root_9_8_5_b0_b8
            · exact ok_root_9_8_5_b0_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7966)
            · exact ok_root_9_8_5_b0_b10
            · exact ok_root_9_8_5_b0_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8065)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8032)
            · exact ok_root_9_8_5_b0_b12
            · exact ok_root_9_8_5_b0_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8098)
            · exact ok_root_9_8_5_b0_b14
            · exact ok_root_9_8_5_b0_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8267)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8199)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8165)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8164)
            · exact ok_root_9_8_5_b0_b16
            · exact ok_root_9_8_5_b0_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8198)
            · exact ok_root_9_8_5_b0_b18
            · exact ok_root_9_8_5_b0_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8233)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8232)
            · exact ok_root_9_8_5_b0_b20
            · exact ok_root_9_8_5_b0_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8266)
            · exact ok_root_9_8_5_b0_b22
            · exact ok_root_9_8_5_b0_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8335)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8301)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8300)
            · exact ok_root_9_8_5_b0_b24
            · exact ok_root_9_8_5_b0_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8334)
            · exact ok_root_9_8_5_b0_b26
            · exact ok_root_9_8_5_b0_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8369)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8368)
            · exact ok_root_9_8_5_b0_b28
            · exact ok_root_9_8_5_b0_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8402)
            · exact ok_root_9_8_5_b0_b30
            · exact ok_root_9_8_5_b0_b31

private theorem ok_root_9_8_5_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_8.l.v).add T3_9.l.v).add T4_8.l.v).add T5_5.r.v) T1_5.l T2_8.l T3_9.l T4_8.l T5_5.r suffix8435 = some suffix8531 := by decide +kernel

private theorem ok_root_9_8_5_b2_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.l.l.v).add T3_9.l.l.v).add T4_8.r.l.v).add T5_5.l.l.v) T1_5.l.l T2_8.l.l T3_9.l.l T4_8.r.l T5_5.l.l suffix8532 = some suffix8565 := by decide +kernel

private theorem ok_root_9_8_5_b2_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.l.l.v).add T3_9.l.l.v).add T4_8.r.l.v).add T5_5.l.r.v) T1_5.l.l T2_8.l.l T3_9.l.l T4_8.r.l T5_5.l.r suffix8565 = some suffix8598 := by decide +kernel

private theorem ok_root_9_8_5_b2_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.l.l.v).add T3_9.l.l.v).add T4_8.r.r.v).add T5_5.l.l.v) T1_5.l.l T2_8.l.l T3_9.l.l T4_8.r.r T5_5.l.l suffix8598 = some suffix8599 := by decide +kernel

private theorem ok_root_9_8_5_b2_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.l.l.v).add T3_9.l.l.v).add T4_8.r.r.v).add T5_5.l.r.v) T1_5.l.l T2_8.l.l T3_9.l.l T4_8.r.r T5_5.l.r suffix8599 = some suffix8600 := by decide +kernel

private theorem ok_root_9_8_5_b2_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.l.l.v).add T3_9.l.r.v).add T4_8.r.l.v).add T5_5.l.l.v) T1_5.l.l T2_8.l.l T3_9.l.r T4_8.r.l T5_5.l.l suffix8600 = some suffix8633 := by decide +kernel

private theorem ok_root_9_8_5_b2_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.l.l.v).add T3_9.l.r.v).add T4_8.r.l.v).add T5_5.l.r.v) T1_5.l.l T2_8.l.l T3_9.l.r T4_8.r.l T5_5.l.r suffix8633 = some suffix8666 := by decide +kernel

private theorem ok_root_9_8_5_b2_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.l.l.v).add T3_9.l.r.v).add T4_8.r.r.v).add T5_5.l.l.v) T1_5.l.l T2_8.l.l T3_9.l.r T4_8.r.r T5_5.l.l suffix8666 = some suffix8667 := by decide +kernel

private theorem ok_root_9_8_5_b2_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.l.l.v).add T3_9.l.r.v).add T4_8.r.r.v).add T5_5.l.r.v) T1_5.l.l T2_8.l.l T3_9.l.r T4_8.r.r T5_5.l.r suffix8667 = some suffix8693 := by decide +kernel

private theorem ok_root_9_8_5_b2_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.l.r.v).add T3_9.l.l.v).add T4_8.r.l.v).add T5_5.l.l.v) T1_5.l.l T2_8.l.r T3_9.l.l T4_8.r.l T5_5.l.l suffix8693 = some suffix8722 := by decide +kernel

private theorem ok_root_9_8_5_b2_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.l.r.v).add T3_9.l.l.v).add T4_8.r.l.v).add T5_5.l.r.v) T1_5.l.l T2_8.l.r T3_9.l.l T4_8.r.l T5_5.l.r suffix8722 = some suffix8752 := by decide +kernel

private theorem ok_root_9_8_5_b2_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.l.r.v).add T3_9.l.l.v).add T4_8.r.r.v).add T5_5.l.l.v) T1_5.l.l T2_8.l.r T3_9.l.l T4_8.r.r T5_5.l.l suffix8752 = some suffix8753 := by decide +kernel

private theorem ok_root_9_8_5_b2_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.l.r.v).add T3_9.l.l.v).add T4_8.r.r.v).add T5_5.l.r.v) T1_5.l.l T2_8.l.r T3_9.l.l T4_8.r.r T5_5.l.r suffix8753 = some suffix8754 := by decide +kernel

private theorem ok_root_9_8_5_b2_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.l.r.v).add T3_9.l.r.v).add T4_8.r.l.v).add T5_5.l.l.v) T1_5.l.l T2_8.l.r T3_9.l.r T4_8.r.l T5_5.l.l suffix8754 = some suffix8787 := by decide +kernel

private theorem ok_root_9_8_5_b2_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.l.r.v).add T3_9.l.r.v).add T4_8.r.l.v).add T5_5.l.r.v) T1_5.l.l T2_8.l.r T3_9.l.r T4_8.r.l T5_5.l.r suffix8787 = some suffix8820 := by decide +kernel

private theorem ok_root_9_8_5_b2_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.l.r.v).add T3_9.l.r.v).add T4_8.r.r.v).add T5_5.l.l.v) T1_5.l.l T2_8.l.r T3_9.l.r T4_8.r.r T5_5.l.l suffix8820 = some suffix8839 := by decide +kernel

private theorem ok_root_9_8_5_b2_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.l.r.v).add T3_9.l.r.v).add T4_8.r.r.v).add T5_5.l.r.v) T1_5.l.l T2_8.l.r T3_9.l.r T4_8.r.r T5_5.l.r suffix8839 = some suffix8866 := by decide +kernel

private theorem ok_root_9_8_5_b2_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.l.l.v).add T3_9.l.l.v).add T4_8.r.l.v).add T5_5.l.l.v) T1_5.l.r T2_8.l.l T3_9.l.l T4_8.r.l T5_5.l.l suffix8866 = some suffix8867 := by decide +kernel

private theorem ok_root_9_8_5_b2_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.l.l.v).add T3_9.l.l.v).add T4_8.r.l.v).add T5_5.l.r.v) T1_5.l.r T2_8.l.l T3_9.l.l T4_8.r.l T5_5.l.r suffix8867 = some suffix8868 := by decide +kernel

private theorem ok_root_9_8_5_b2_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.l.l.v).add T3_9.l.l.v).add T4_8.r.r.v).add T5_5.l.l.v) T1_5.l.r T2_8.l.l T3_9.l.l T4_8.r.r T5_5.l.l suffix8868 = some suffix8869 := by decide +kernel

private theorem ok_root_9_8_5_b2_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.l.l.v).add T3_9.l.l.v).add T4_8.r.r.v).add T5_5.l.r.v) T1_5.l.r T2_8.l.l T3_9.l.l T4_8.r.r T5_5.l.r suffix8869 = some suffix8870 := by decide +kernel

private theorem ok_root_9_8_5_b2_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.l.l.v).add T3_9.l.r.v).add T4_8.r.l.v).add T5_5.l.l.v) T1_5.l.r T2_8.l.l T3_9.l.r T4_8.r.l T5_5.l.l suffix8870 = some suffix8871 := by decide +kernel

private theorem ok_root_9_8_5_b2_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.l.l.v).add T3_9.l.r.v).add T4_8.r.l.v).add T5_5.l.r.v) T1_5.l.r T2_8.l.l T3_9.l.r T4_8.r.l T5_5.l.r suffix8871 = some suffix8872 := by decide +kernel

private theorem ok_root_9_8_5_b2_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.l.l.v).add T3_9.l.r.v).add T4_8.r.r.v).add T5_5.l.l.v) T1_5.l.r T2_8.l.l T3_9.l.r T4_8.r.r T5_5.l.l suffix8872 = some suffix8873 := by decide +kernel

private theorem ok_root_9_8_5_b2_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.l.l.v).add T3_9.l.r.v).add T4_8.r.r.v).add T5_5.l.r.v) T1_5.l.r T2_8.l.l T3_9.l.r T4_8.r.r T5_5.l.r suffix8873 = some suffix8874 := by decide +kernel

private theorem ok_root_9_8_5_b2_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.l.r.v).add T3_9.l.l.v).add T4_8.r.l.v).add T5_5.l.l.v) T1_5.l.r T2_8.l.r T3_9.l.l T4_8.r.l T5_5.l.l suffix8874 = some suffix8875 := by decide +kernel

private theorem ok_root_9_8_5_b2_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.l.r.v).add T3_9.l.l.v).add T4_8.r.l.v).add T5_5.l.r.v) T1_5.l.r T2_8.l.r T3_9.l.l T4_8.r.l T5_5.l.r suffix8875 = some suffix8876 := by decide +kernel

private theorem ok_root_9_8_5_b2_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.l.r.v).add T3_9.l.l.v).add T4_8.r.r.v).add T5_5.l.l.v) T1_5.l.r T2_8.l.r T3_9.l.l T4_8.r.r T5_5.l.l suffix8876 = some suffix8877 := by decide +kernel

private theorem ok_root_9_8_5_b2_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.l.r.v).add T3_9.l.l.v).add T4_8.r.r.v).add T5_5.l.r.v) T1_5.l.r T2_8.l.r T3_9.l.l T4_8.r.r T5_5.l.r suffix8877 = some suffix8878 := by decide +kernel

private theorem ok_root_9_8_5_b2_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.l.r.v).add T3_9.l.r.v).add T4_8.r.l.v).add T5_5.l.l.v) T1_5.l.r T2_8.l.r T3_9.l.r T4_8.r.l T5_5.l.l suffix8878 = some suffix8911 := by decide +kernel

private theorem ok_root_9_8_5_b2_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.l.r.v).add T3_9.l.r.v).add T4_8.r.l.v).add T5_5.l.r.v) T1_5.l.r T2_8.l.r T3_9.l.r T4_8.r.l T5_5.l.r suffix8911 = some suffix8944 := by decide +kernel

private theorem ok_root_9_8_5_b2_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.l.r.v).add T3_9.l.r.v).add T4_8.r.r.v).add T5_5.l.l.v) T1_5.l.r T2_8.l.r T3_9.l.r T4_8.r.r T5_5.l.l suffix8944 = some suffix8945 := by decide +kernel

private theorem ok_root_9_8_5_b2_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.l.r.v).add T3_9.l.r.v).add T4_8.r.r.v).add T5_5.l.r.v) T1_5.l.r T2_8.l.r T3_9.l.r T4_8.r.r T5_5.l.r suffix8945 = some suffix8946 := by decide +kernel

private theorem ok_root_9_8_5_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_8.l.v).add T3_9.l.v).add T4_8.r.v).add T5_5.l.v) T1_5.l T2_8.l T3_9.l T4_8.r T5_5.l suffix8531 = some suffix8946 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_5.l T2_8.l T3_9.l T4_8.r T5_5.l suffix8532 = some suffix8946
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8866)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8693)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8600)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8598)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8565)
            · exact ok_root_9_8_5_b2_b0
            · exact ok_root_9_8_5_b2_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8599)
            · exact ok_root_9_8_5_b2_b2
            · exact ok_root_9_8_5_b2_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8666)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8633)
            · exact ok_root_9_8_5_b2_b4
            · exact ok_root_9_8_5_b2_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8667)
            · exact ok_root_9_8_5_b2_b6
            · exact ok_root_9_8_5_b2_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8754)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8752)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8722)
            · exact ok_root_9_8_5_b2_b8
            · exact ok_root_9_8_5_b2_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8753)
            · exact ok_root_9_8_5_b2_b10
            · exact ok_root_9_8_5_b2_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8820)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8787)
            · exact ok_root_9_8_5_b2_b12
            · exact ok_root_9_8_5_b2_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8839)
            · exact ok_root_9_8_5_b2_b14
            · exact ok_root_9_8_5_b2_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8874)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8870)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8868)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8867)
            · exact ok_root_9_8_5_b2_b16
            · exact ok_root_9_8_5_b2_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8869)
            · exact ok_root_9_8_5_b2_b18
            · exact ok_root_9_8_5_b2_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8872)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8871)
            · exact ok_root_9_8_5_b2_b20
            · exact ok_root_9_8_5_b2_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8873)
            · exact ok_root_9_8_5_b2_b22
            · exact ok_root_9_8_5_b2_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8878)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8876)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8875)
            · exact ok_root_9_8_5_b2_b24
            · exact ok_root_9_8_5_b2_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8877)
            · exact ok_root_9_8_5_b2_b26
            · exact ok_root_9_8_5_b2_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8944)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8911)
            · exact ok_root_9_8_5_b2_b28
            · exact ok_root_9_8_5_b2_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8945)
            · exact ok_root_9_8_5_b2_b30
            · exact ok_root_9_8_5_b2_b31

private theorem ok_root_9_8_5_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_8.l.v).add T3_9.l.v).add T4_8.r.v).add T5_5.r.v) T1_5.l T2_8.l T3_9.l T4_8.r T5_5.r suffix8946 = some suffix9083 := by decide +kernel

private theorem ok_root_9_8_5_b4_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.l.l.v).add T3_9.r.l.v).add T4_8.l.l.v).add T5_5.l.l.v) T1_5.l.l T2_8.l.l T3_9.r.l T4_8.l.l T5_5.l.l suffix9084 = some suffix9117 := by decide +kernel

private theorem ok_root_9_8_5_b4_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.l.l.v).add T3_9.r.l.v).add T4_8.l.l.v).add T5_5.l.r.v) T1_5.l.l T2_8.l.l T3_9.r.l T4_8.l.l T5_5.l.r suffix9117 = some suffix9143 := by decide +kernel

private theorem ok_root_9_8_5_b4_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.l.l.v).add T3_9.r.l.v).add T4_8.l.r.v).add T5_5.l.l.v) T1_5.l.l T2_8.l.l T3_9.r.l T4_8.l.r T5_5.l.l suffix9143 = some suffix9176 := by decide +kernel

private theorem ok_root_9_8_5_b4_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.l.l.v).add T3_9.r.l.v).add T4_8.l.r.v).add T5_5.l.r.v) T1_5.l.l T2_8.l.l T3_9.r.l T4_8.l.r T5_5.l.r suffix9176 = some suffix9209 := by decide +kernel

private theorem ok_root_9_8_5_b4_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.l.l.v).add T3_9.r.r.v).add T4_8.l.l.v).add T5_5.l.l.v) T1_5.l.l T2_8.l.l T3_9.r.r T4_8.l.l T5_5.l.l suffix9209 = some suffix9210 := by decide +kernel

private theorem ok_root_9_8_5_b4_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.l.l.v).add T3_9.r.r.v).add T4_8.l.l.v).add T5_5.l.r.v) T1_5.l.l T2_8.l.l T3_9.r.r T4_8.l.l T5_5.l.r suffix9210 = some suffix9211 := by decide +kernel

private theorem ok_root_9_8_5_b4_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.l.l.v).add T3_9.r.r.v).add T4_8.l.r.v).add T5_5.l.l.v) T1_5.l.l T2_8.l.l T3_9.r.r T4_8.l.r T5_5.l.l suffix9211 = some suffix9212 := by decide +kernel

private theorem ok_root_9_8_5_b4_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.l.l.v).add T3_9.r.r.v).add T4_8.l.r.v).add T5_5.l.r.v) T1_5.l.l T2_8.l.l T3_9.r.r T4_8.l.r T5_5.l.r suffix9212 = some suffix9213 := by decide +kernel

private theorem ok_root_9_8_5_b4_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.l.r.v).add T3_9.r.l.v).add T4_8.l.l.v).add T5_5.l.l.v) T1_5.l.l T2_8.l.r T3_9.r.l T4_8.l.l T5_5.l.l suffix9213 = some suffix9246 := by decide +kernel

private theorem ok_root_9_8_5_b4_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.l.r.v).add T3_9.r.l.v).add T4_8.l.l.v).add T5_5.l.r.v) T1_5.l.l T2_8.l.r T3_9.r.l T4_8.l.l T5_5.l.r suffix9246 = some suffix9276 := by decide +kernel

private theorem ok_root_9_8_5_b4_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.l.r.v).add T3_9.r.l.v).add T4_8.l.r.v).add T5_5.l.l.v) T1_5.l.l T2_8.l.r T3_9.r.l T4_8.l.r T5_5.l.l suffix9276 = some suffix9309 := by decide +kernel

private theorem ok_root_9_8_5_b4_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.l.r.v).add T3_9.r.l.v).add T4_8.l.r.v).add T5_5.l.r.v) T1_5.l.l T2_8.l.r T3_9.r.l T4_8.l.r T5_5.l.r suffix9309 = some suffix9342 := by decide +kernel

private theorem ok_root_9_8_5_b4_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.l.r.v).add T3_9.r.r.v).add T4_8.l.l.v).add T5_5.l.l.v) T1_5.l.l T2_8.l.r T3_9.r.r T4_8.l.l T5_5.l.l suffix9342 = some suffix9343 := by decide +kernel

private theorem ok_root_9_8_5_b4_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.l.r.v).add T3_9.r.r.v).add T4_8.l.l.v).add T5_5.l.r.v) T1_5.l.l T2_8.l.r T3_9.r.r T4_8.l.l T5_5.l.r suffix9343 = some suffix9344 := by decide +kernel

private theorem ok_root_9_8_5_b4_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.l.r.v).add T3_9.r.r.v).add T4_8.l.r.v).add T5_5.l.l.v) T1_5.l.l T2_8.l.r T3_9.r.r T4_8.l.r T5_5.l.l suffix9344 = some suffix9376 := by decide +kernel

private theorem ok_root_9_8_5_b4_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.l.r.v).add T3_9.r.r.v).add T4_8.l.r.v).add T5_5.l.r.v) T1_5.l.l T2_8.l.r T3_9.r.r T4_8.l.r T5_5.l.r suffix9376 = some suffix9403 := by decide +kernel

private theorem ok_root_9_8_5_b4_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.l.l.v).add T3_9.r.l.v).add T4_8.l.l.v).add T5_5.l.l.v) T1_5.l.r T2_8.l.l T3_9.r.l T4_8.l.l T5_5.l.l suffix9403 = some suffix9429 := by decide +kernel

private theorem ok_root_9_8_5_b4_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.l.l.v).add T3_9.r.l.v).add T4_8.l.l.v).add T5_5.l.r.v) T1_5.l.r T2_8.l.l T3_9.r.l T4_8.l.l T5_5.l.r suffix9429 = some suffix9430 := by decide +kernel

private theorem ok_root_9_8_5_b4_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.l.l.v).add T3_9.r.l.v).add T4_8.l.r.v).add T5_5.l.l.v) T1_5.l.r T2_8.l.l T3_9.r.l T4_8.l.r T5_5.l.l suffix9430 = some suffix9460 := by decide +kernel

private theorem ok_root_9_8_5_b4_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.l.l.v).add T3_9.r.l.v).add T4_8.l.r.v).add T5_5.l.r.v) T1_5.l.r T2_8.l.l T3_9.r.l T4_8.l.r T5_5.l.r suffix9460 = some suffix9461 := by decide +kernel

private theorem ok_root_9_8_5_b4_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.l.l.v).add T3_9.r.r.v).add T4_8.l.l.v).add T5_5.l.l.v) T1_5.l.r T2_8.l.l T3_9.r.r T4_8.l.l T5_5.l.l suffix9461 = some suffix9462 := by decide +kernel

private theorem ok_root_9_8_5_b4_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.l.l.v).add T3_9.r.r.v).add T4_8.l.l.v).add T5_5.l.r.v) T1_5.l.r T2_8.l.l T3_9.r.r T4_8.l.l T5_5.l.r suffix9462 = some suffix9463 := by decide +kernel

private theorem ok_root_9_8_5_b4_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.l.l.v).add T3_9.r.r.v).add T4_8.l.r.v).add T5_5.l.l.v) T1_5.l.r T2_8.l.l T3_9.r.r T4_8.l.r T5_5.l.l suffix9463 = some suffix9464 := by decide +kernel

private theorem ok_root_9_8_5_b4_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.l.l.v).add T3_9.r.r.v).add T4_8.l.r.v).add T5_5.l.r.v) T1_5.l.r T2_8.l.l T3_9.r.r T4_8.l.r T5_5.l.r suffix9464 = some suffix9465 := by decide +kernel

private theorem ok_root_9_8_5_b4_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.l.r.v).add T3_9.r.l.v).add T4_8.l.l.v).add T5_5.l.l.v) T1_5.l.r T2_8.l.r T3_9.r.l T4_8.l.l T5_5.l.l suffix9465 = some suffix9498 := by decide +kernel

private theorem ok_root_9_8_5_b4_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.l.r.v).add T3_9.r.l.v).add T4_8.l.l.v).add T5_5.l.r.v) T1_5.l.r T2_8.l.r T3_9.r.l T4_8.l.l T5_5.l.r suffix9498 = some suffix9499 := by decide +kernel

private theorem ok_root_9_8_5_b4_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.l.r.v).add T3_9.r.l.v).add T4_8.l.r.v).add T5_5.l.l.v) T1_5.l.r T2_8.l.r T3_9.r.l T4_8.l.r T5_5.l.l suffix9499 = some suffix9532 := by decide +kernel

private theorem ok_root_9_8_5_b4_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.l.r.v).add T3_9.r.l.v).add T4_8.l.r.v).add T5_5.l.r.v) T1_5.l.r T2_8.l.r T3_9.r.l T4_8.l.r T5_5.l.r suffix9532 = some suffix9565 := by decide +kernel

private theorem ok_root_9_8_5_b4_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.l.r.v).add T3_9.r.r.v).add T4_8.l.l.v).add T5_5.l.l.v) T1_5.l.r T2_8.l.r T3_9.r.r T4_8.l.l T5_5.l.l suffix9565 = some suffix9566 := by decide +kernel

private theorem ok_root_9_8_5_b4_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.l.r.v).add T3_9.r.r.v).add T4_8.l.l.v).add T5_5.l.r.v) T1_5.l.r T2_8.l.r T3_9.r.r T4_8.l.l T5_5.l.r suffix9566 = some suffix9567 := by decide +kernel

private theorem ok_root_9_8_5_b4_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.l.r.v).add T3_9.r.r.v).add T4_8.l.r.v).add T5_5.l.l.v) T1_5.l.r T2_8.l.r T3_9.r.r T4_8.l.r T5_5.l.l suffix9567 = some suffix9594 := by decide +kernel

private theorem ok_root_9_8_5_b4_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.l.r.v).add T3_9.r.r.v).add T4_8.l.r.v).add T5_5.l.r.v) T1_5.l.r T2_8.l.r T3_9.r.r T4_8.l.r T5_5.l.r suffix9594 = some suffix9595 := by decide +kernel

private theorem ok_root_9_8_5_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_8.l.v).add T3_9.r.v).add T4_8.l.v).add T5_5.l.v) T1_5.l T2_8.l T3_9.r T4_8.l T5_5.l suffix9083 = some suffix9595 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_5.l T2_8.l T3_9.r T4_8.l T5_5.l suffix9084 = some suffix9595
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9403)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9213)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9209)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9143)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9117)
            · exact ok_root_9_8_5_b4_b0
            · exact ok_root_9_8_5_b4_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9176)
            · exact ok_root_9_8_5_b4_b2
            · exact ok_root_9_8_5_b4_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9211)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9210)
            · exact ok_root_9_8_5_b4_b4
            · exact ok_root_9_8_5_b4_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9212)
            · exact ok_root_9_8_5_b4_b6
            · exact ok_root_9_8_5_b4_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9342)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9276)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9246)
            · exact ok_root_9_8_5_b4_b8
            · exact ok_root_9_8_5_b4_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9309)
            · exact ok_root_9_8_5_b4_b10
            · exact ok_root_9_8_5_b4_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9344)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9343)
            · exact ok_root_9_8_5_b4_b12
            · exact ok_root_9_8_5_b4_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9376)
            · exact ok_root_9_8_5_b4_b14
            · exact ok_root_9_8_5_b4_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9465)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9461)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9430)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9429)
            · exact ok_root_9_8_5_b4_b16
            · exact ok_root_9_8_5_b4_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9460)
            · exact ok_root_9_8_5_b4_b18
            · exact ok_root_9_8_5_b4_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9463)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9462)
            · exact ok_root_9_8_5_b4_b20
            · exact ok_root_9_8_5_b4_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9464)
            · exact ok_root_9_8_5_b4_b22
            · exact ok_root_9_8_5_b4_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9565)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9499)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9498)
            · exact ok_root_9_8_5_b4_b24
            · exact ok_root_9_8_5_b4_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9532)
            · exact ok_root_9_8_5_b4_b26
            · exact ok_root_9_8_5_b4_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9567)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9566)
            · exact ok_root_9_8_5_b4_b28
            · exact ok_root_9_8_5_b4_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9594)
            · exact ok_root_9_8_5_b4_b30
            · exact ok_root_9_8_5_b4_b31

private theorem ok_root_9_8_5_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_8.l.v).add T3_9.r.v).add T4_8.l.v).add T5_5.r.v) T1_5.l T2_8.l T3_9.r T4_8.l T5_5.r suffix9595 = some suffix9612 := by decide +kernel

private theorem ok_root_9_8_5_b6_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.l.l.v).add T3_9.r.l.v).add T4_8.r.l.v).add T5_5.l.l.v) T1_5.l.l T2_8.l.l T3_9.r.l T4_8.r.l T5_5.l.l suffix9613 = some suffix9646 := by decide +kernel

private theorem ok_root_9_8_5_b6_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.l.l.v).add T3_9.r.l.v).add T4_8.r.l.v).add T5_5.l.r.v) T1_5.l.l T2_8.l.l T3_9.r.l T4_8.r.l T5_5.l.r suffix9646 = some suffix9679 := by decide +kernel

private theorem ok_root_9_8_5_b6_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.l.l.v).add T3_9.r.l.v).add T4_8.r.r.v).add T5_5.l.l.v) T1_5.l.l T2_8.l.l T3_9.r.l T4_8.r.r T5_5.l.l suffix9679 = some suffix9680 := by decide +kernel

private theorem ok_root_9_8_5_b6_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.l.l.v).add T3_9.r.l.v).add T4_8.r.r.v).add T5_5.l.r.v) T1_5.l.l T2_8.l.l T3_9.r.l T4_8.r.r T5_5.l.r suffix9680 = some suffix9700 := by decide +kernel

private theorem ok_root_9_8_5_b6_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.l.l.v).add T3_9.r.r.v).add T4_8.r.l.v).add T5_5.l.l.v) T1_5.l.l T2_8.l.l T3_9.r.r T4_8.r.l T5_5.l.l suffix9700 = some suffix9701 := by decide +kernel

private theorem ok_root_9_8_5_b6_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.l.l.v).add T3_9.r.r.v).add T4_8.r.l.v).add T5_5.l.r.v) T1_5.l.l T2_8.l.l T3_9.r.r T4_8.r.l T5_5.l.r suffix9701 = some suffix9702 := by decide +kernel

private theorem ok_root_9_8_5_b6_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.l.l.v).add T3_9.r.r.v).add T4_8.r.r.v).add T5_5.l.l.v) T1_5.l.l T2_8.l.l T3_9.r.r T4_8.r.r T5_5.l.l suffix9702 = some suffix9703 := by decide +kernel

private theorem ok_root_9_8_5_b6_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.l.l.v).add T3_9.r.r.v).add T4_8.r.r.v).add T5_5.l.r.v) T1_5.l.l T2_8.l.l T3_9.r.r T4_8.r.r T5_5.l.r suffix9703 = some suffix9704 := by decide +kernel

private theorem ok_root_9_8_5_b6_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.l.r.v).add T3_9.r.l.v).add T4_8.r.l.v).add T5_5.l.l.v) T1_5.l.l T2_8.l.r T3_9.r.l T4_8.r.l T5_5.l.l suffix9704 = some suffix9737 := by decide +kernel

private theorem ok_root_9_8_5_b6_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.l.r.v).add T3_9.r.l.v).add T4_8.r.l.v).add T5_5.l.r.v) T1_5.l.l T2_8.l.r T3_9.r.l T4_8.r.l T5_5.l.r suffix9737 = some suffix9770 := by decide +kernel

private theorem ok_root_9_8_5_b6_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.l.r.v).add T3_9.r.l.v).add T4_8.r.r.v).add T5_5.l.l.v) T1_5.l.l T2_8.l.r T3_9.r.l T4_8.r.r T5_5.l.l suffix9770 = some suffix9771 := by decide +kernel

private theorem ok_root_9_8_5_b6_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.l.r.v).add T3_9.r.l.v).add T4_8.r.r.v).add T5_5.l.r.v) T1_5.l.l T2_8.l.r T3_9.r.l T4_8.r.r T5_5.l.r suffix9771 = some suffix9804 := by decide +kernel

private theorem ok_root_9_8_5_b6_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.l.r.v).add T3_9.r.r.v).add T4_8.r.l.v).add T5_5.l.l.v) T1_5.l.l T2_8.l.r T3_9.r.r T4_8.r.l T5_5.l.l suffix9804 = some suffix9835 := by decide +kernel

private theorem ok_root_9_8_5_b6_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.l.r.v).add T3_9.r.r.v).add T4_8.r.l.v).add T5_5.l.r.v) T1_5.l.l T2_8.l.r T3_9.r.r T4_8.r.l T5_5.l.r suffix9835 = some suffix9868 := by decide +kernel

private theorem ok_root_9_8_5_b6_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.l.r.v).add T3_9.r.r.v).add T4_8.r.r.v).add T5_5.l.l.v) T1_5.l.l T2_8.l.r T3_9.r.r T4_8.r.r T5_5.l.l suffix9868 = some suffix9869 := by decide +kernel

private theorem ok_root_9_8_5_b6_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.l.r.v).add T3_9.r.r.v).add T4_8.r.r.v).add T5_5.l.r.v) T1_5.l.l T2_8.l.r T3_9.r.r T4_8.r.r T5_5.l.r suffix9869 = some suffix9897 := by decide +kernel

private theorem ok_root_9_8_5_b6_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.l.l.v).add T3_9.r.l.v).add T4_8.r.l.v).add T5_5.l.l.v) T1_5.l.r T2_8.l.l T3_9.r.l T4_8.r.l T5_5.l.l suffix9897 = some suffix9898 := by decide +kernel

private theorem ok_root_9_8_5_b6_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.l.l.v).add T3_9.r.l.v).add T4_8.r.l.v).add T5_5.l.r.v) T1_5.l.r T2_8.l.l T3_9.r.l T4_8.r.l T5_5.l.r suffix9898 = some suffix9899 := by decide +kernel

private theorem ok_root_9_8_5_b6_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.l.l.v).add T3_9.r.l.v).add T4_8.r.r.v).add T5_5.l.l.v) T1_5.l.r T2_8.l.l T3_9.r.l T4_8.r.r T5_5.l.l suffix9899 = some suffix9900 := by decide +kernel

private theorem ok_root_9_8_5_b6_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.l.l.v).add T3_9.r.l.v).add T4_8.r.r.v).add T5_5.l.r.v) T1_5.l.r T2_8.l.l T3_9.r.l T4_8.r.r T5_5.l.r suffix9900 = some suffix9901 := by decide +kernel

private theorem ok_root_9_8_5_b6_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.l.l.v).add T3_9.r.r.v).add T4_8.r.l.v).add T5_5.l.l.v) T1_5.l.r T2_8.l.l T3_9.r.r T4_8.r.l T5_5.l.l suffix9901 = some suffix9902 := by decide +kernel

private theorem ok_root_9_8_5_b6_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.l.l.v).add T3_9.r.r.v).add T4_8.r.l.v).add T5_5.l.r.v) T1_5.l.r T2_8.l.l T3_9.r.r T4_8.r.l T5_5.l.r suffix9902 = some suffix9903 := by decide +kernel

private theorem ok_root_9_8_5_b6_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.l.l.v).add T3_9.r.r.v).add T4_8.r.r.v).add T5_5.l.l.v) T1_5.l.r T2_8.l.l T3_9.r.r T4_8.r.r T5_5.l.l suffix9903 = some suffix9904 := by decide +kernel

private theorem ok_root_9_8_5_b6_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.l.l.v).add T3_9.r.r.v).add T4_8.r.r.v).add T5_5.l.r.v) T1_5.l.r T2_8.l.l T3_9.r.r T4_8.r.r T5_5.l.r suffix9904 = some suffix9905 := by decide +kernel

private theorem ok_root_9_8_5_b6_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.l.r.v).add T3_9.r.l.v).add T4_8.r.l.v).add T5_5.l.l.v) T1_5.l.r T2_8.l.r T3_9.r.l T4_8.r.l T5_5.l.l suffix9905 = some suffix9938 := by decide +kernel

private theorem ok_root_9_8_5_b6_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.l.r.v).add T3_9.r.l.v).add T4_8.r.l.v).add T5_5.l.r.v) T1_5.l.r T2_8.l.r T3_9.r.l T4_8.r.l T5_5.l.r suffix9938 = some suffix9971 := by decide +kernel

private theorem ok_root_9_8_5_b6_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.l.r.v).add T3_9.r.l.v).add T4_8.r.r.v).add T5_5.l.l.v) T1_5.l.r T2_8.l.r T3_9.r.l T4_8.r.r T5_5.l.l suffix9971 = some suffix9972 := by decide +kernel

private theorem ok_root_9_8_5_b6_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.l.r.v).add T3_9.r.l.v).add T4_8.r.r.v).add T5_5.l.r.v) T1_5.l.r T2_8.l.r T3_9.r.l T4_8.r.r T5_5.l.r suffix9972 = some suffix9973 := by decide +kernel

private theorem ok_root_9_8_5_b6_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.l.r.v).add T3_9.r.r.v).add T4_8.r.l.v).add T5_5.l.l.v) T1_5.l.r T2_8.l.r T3_9.r.r T4_8.r.l T5_5.l.l suffix9973 = some suffix9999 := by decide +kernel

private theorem ok_root_9_8_5_b6_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.l.r.v).add T3_9.r.r.v).add T4_8.r.l.v).add T5_5.l.r.v) T1_5.l.r T2_8.l.r T3_9.r.r T4_8.r.l T5_5.l.r suffix9999 = some suffix10000 := by decide +kernel

private theorem ok_root_9_8_5_b6_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.l.r.v).add T3_9.r.r.v).add T4_8.r.r.v).add T5_5.l.l.v) T1_5.l.r T2_8.l.r T3_9.r.r T4_8.r.r T5_5.l.l suffix10000 = some suffix10001 := by decide +kernel

private theorem ok_root_9_8_5_b6_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.l.r.v).add T3_9.r.r.v).add T4_8.r.r.v).add T5_5.l.r.v) T1_5.l.r T2_8.l.r T3_9.r.r T4_8.r.r T5_5.l.r suffix10001 = some suffix10002 := by decide +kernel

private theorem ok_root_9_8_5_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_8.l.v).add T3_9.r.v).add T4_8.r.v).add T5_5.l.v) T1_5.l T2_8.l T3_9.r T4_8.r T5_5.l suffix9612 = some suffix10002 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_5.l T2_8.l T3_9.r T4_8.r T5_5.l suffix9613 = some suffix10002
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9897)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9704)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9700)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9679)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9646)
            · exact ok_root_9_8_5_b6_b0
            · exact ok_root_9_8_5_b6_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9680)
            · exact ok_root_9_8_5_b6_b2
            · exact ok_root_9_8_5_b6_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9702)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9701)
            · exact ok_root_9_8_5_b6_b4
            · exact ok_root_9_8_5_b6_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9703)
            · exact ok_root_9_8_5_b6_b6
            · exact ok_root_9_8_5_b6_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9804)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9770)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9737)
            · exact ok_root_9_8_5_b6_b8
            · exact ok_root_9_8_5_b6_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9771)
            · exact ok_root_9_8_5_b6_b10
            · exact ok_root_9_8_5_b6_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9868)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9835)
            · exact ok_root_9_8_5_b6_b12
            · exact ok_root_9_8_5_b6_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9869)
            · exact ok_root_9_8_5_b6_b14
            · exact ok_root_9_8_5_b6_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9905)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9901)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9899)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9898)
            · exact ok_root_9_8_5_b6_b16
            · exact ok_root_9_8_5_b6_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9900)
            · exact ok_root_9_8_5_b6_b18
            · exact ok_root_9_8_5_b6_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9903)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9902)
            · exact ok_root_9_8_5_b6_b20
            · exact ok_root_9_8_5_b6_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9904)
            · exact ok_root_9_8_5_b6_b22
            · exact ok_root_9_8_5_b6_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9973)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9971)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9938)
            · exact ok_root_9_8_5_b6_b24
            · exact ok_root_9_8_5_b6_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9972)
            · exact ok_root_9_8_5_b6_b26
            · exact ok_root_9_8_5_b6_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10000)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9999)
            · exact ok_root_9_8_5_b6_b28
            · exact ok_root_9_8_5_b6_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10001)
            · exact ok_root_9_8_5_b6_b30
            · exact ok_root_9_8_5_b6_b31

private theorem ok_root_9_8_5_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_8.l.v).add T3_9.r.v).add T4_8.r.v).add T5_5.r.v) T1_5.l T2_8.l T3_9.r T4_8.r T5_5.r suffix10002 = some suffix10195 := by decide +kernel

private theorem ok_root_9_8_5_b8_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.r.l.v).add T3_9.l.l.v).add T4_8.l.l.v).add T5_5.l.l.v) T1_5.l.l T2_8.r.l T3_9.l.l T4_8.l.l T5_5.l.l suffix10196 = some suffix10229 := by decide +kernel

private theorem ok_root_9_8_5_b8_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.r.l.v).add T3_9.l.l.v).add T4_8.l.l.v).add T5_5.l.r.v) T1_5.l.l T2_8.r.l T3_9.l.l T4_8.l.l T5_5.l.r suffix10229 = some suffix10230 := by decide +kernel

private theorem ok_root_9_8_5_b8_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.r.l.v).add T3_9.l.l.v).add T4_8.l.r.v).add T5_5.l.l.v) T1_5.l.l T2_8.r.l T3_9.l.l T4_8.l.r T5_5.l.l suffix10230 = some suffix10259 := by decide +kernel

private theorem ok_root_9_8_5_b8_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.r.l.v).add T3_9.l.l.v).add T4_8.l.r.v).add T5_5.l.r.v) T1_5.l.l T2_8.r.l T3_9.l.l T4_8.l.r T5_5.l.r suffix10259 = some suffix10260 := by decide +kernel

private theorem ok_root_9_8_5_b8_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.r.l.v).add T3_9.l.r.v).add T4_8.l.l.v).add T5_5.l.l.v) T1_5.l.l T2_8.r.l T3_9.l.r T4_8.l.l T5_5.l.l suffix10260 = some suffix10293 := by decide +kernel

private theorem ok_root_9_8_5_b8_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.r.l.v).add T3_9.l.r.v).add T4_8.l.l.v).add T5_5.l.r.v) T1_5.l.l T2_8.r.l T3_9.l.r T4_8.l.l T5_5.l.r suffix10293 = some suffix10294 := by decide +kernel

private theorem ok_root_9_8_5_b8_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.r.l.v).add T3_9.l.r.v).add T4_8.l.r.v).add T5_5.l.l.v) T1_5.l.l T2_8.r.l T3_9.l.r T4_8.l.r T5_5.l.l suffix10294 = some suffix10327 := by decide +kernel

private theorem ok_root_9_8_5_b8_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.r.l.v).add T3_9.l.r.v).add T4_8.l.r.v).add T5_5.l.r.v) T1_5.l.l T2_8.r.l T3_9.l.r T4_8.l.r T5_5.l.r suffix10327 = some suffix10360 := by decide +kernel

private theorem ok_root_9_8_5_b8_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.r.r.v).add T3_9.l.l.v).add T4_8.l.l.v).add T5_5.l.l.v) T1_5.l.l T2_8.r.r T3_9.l.l T4_8.l.l T5_5.l.l suffix10360 = some suffix10361 := by decide +kernel

private theorem ok_root_9_8_5_b8_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.r.r.v).add T3_9.l.l.v).add T4_8.l.l.v).add T5_5.l.r.v) T1_5.l.l T2_8.r.r T3_9.l.l T4_8.l.l T5_5.l.r suffix10361 = some suffix10362 := by decide +kernel

private theorem ok_root_9_8_5_b8_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.r.r.v).add T3_9.l.l.v).add T4_8.l.r.v).add T5_5.l.l.v) T1_5.l.l T2_8.r.r T3_9.l.l T4_8.l.r T5_5.l.l suffix10362 = some suffix10363 := by decide +kernel

private theorem ok_root_9_8_5_b8_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.r.r.v).add T3_9.l.l.v).add T4_8.l.r.v).add T5_5.l.r.v) T1_5.l.l T2_8.r.r T3_9.l.l T4_8.l.r T5_5.l.r suffix10363 = some suffix10364 := by decide +kernel

private theorem ok_root_9_8_5_b8_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.r.r.v).add T3_9.l.r.v).add T4_8.l.l.v).add T5_5.l.l.v) T1_5.l.l T2_8.r.r T3_9.l.r T4_8.l.l T5_5.l.l suffix10364 = some suffix10365 := by decide +kernel

private theorem ok_root_9_8_5_b8_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.r.r.v).add T3_9.l.r.v).add T4_8.l.l.v).add T5_5.l.r.v) T1_5.l.l T2_8.r.r T3_9.l.r T4_8.l.l T5_5.l.r suffix10365 = some suffix10366 := by decide +kernel

private theorem ok_root_9_8_5_b8_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.r.r.v).add T3_9.l.r.v).add T4_8.l.r.v).add T5_5.l.l.v) T1_5.l.l T2_8.r.r T3_9.l.r T4_8.l.r T5_5.l.l suffix10366 = some suffix10385 := by decide +kernel

private theorem ok_root_9_8_5_b8_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.r.r.v).add T3_9.l.r.v).add T4_8.l.r.v).add T5_5.l.r.v) T1_5.l.l T2_8.r.r T3_9.l.r T4_8.l.r T5_5.l.r suffix10385 = some suffix10386 := by decide +kernel

private theorem ok_root_9_8_5_b8_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.r.l.v).add T3_9.l.l.v).add T4_8.l.l.v).add T5_5.l.l.v) T1_5.l.r T2_8.r.l T3_9.l.l T4_8.l.l T5_5.l.l suffix10386 = some suffix10419 := by decide +kernel

private theorem ok_root_9_8_5_b8_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.r.l.v).add T3_9.l.l.v).add T4_8.l.l.v).add T5_5.l.r.v) T1_5.l.r T2_8.r.l T3_9.l.l T4_8.l.l T5_5.l.r suffix10419 = some suffix10420 := by decide +kernel

private theorem ok_root_9_8_5_b8_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.r.l.v).add T3_9.l.l.v).add T4_8.l.r.v).add T5_5.l.l.v) T1_5.l.r T2_8.r.l T3_9.l.l T4_8.l.r T5_5.l.l suffix10420 = some suffix10450 := by decide +kernel

private theorem ok_root_9_8_5_b8_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.r.l.v).add T3_9.l.l.v).add T4_8.l.r.v).add T5_5.l.r.v) T1_5.l.r T2_8.r.l T3_9.l.l T4_8.l.r T5_5.l.r suffix10450 = some suffix10451 := by decide +kernel

private theorem ok_root_9_8_5_b8_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.r.l.v).add T3_9.l.r.v).add T4_8.l.l.v).add T5_5.l.l.v) T1_5.l.r T2_8.r.l T3_9.l.r T4_8.l.l T5_5.l.l suffix10451 = some suffix10484 := by decide +kernel

private theorem ok_root_9_8_5_b8_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.r.l.v).add T3_9.l.r.v).add T4_8.l.l.v).add T5_5.l.r.v) T1_5.l.r T2_8.r.l T3_9.l.r T4_8.l.l T5_5.l.r suffix10484 = some suffix10485 := by decide +kernel

private theorem ok_root_9_8_5_b8_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.r.l.v).add T3_9.l.r.v).add T4_8.l.r.v).add T5_5.l.l.v) T1_5.l.r T2_8.r.l T3_9.l.r T4_8.l.r T5_5.l.l suffix10485 = some suffix10518 := by decide +kernel

private theorem ok_root_9_8_5_b8_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.r.l.v).add T3_9.l.r.v).add T4_8.l.r.v).add T5_5.l.r.v) T1_5.l.r T2_8.r.l T3_9.l.r T4_8.l.r T5_5.l.r suffix10518 = some suffix10551 := by decide +kernel

private theorem ok_root_9_8_5_b8_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.r.r.v).add T3_9.l.l.v).add T4_8.l.l.v).add T5_5.l.l.v) T1_5.l.r T2_8.r.r T3_9.l.l T4_8.l.l T5_5.l.l suffix10551 = some suffix10552 := by decide +kernel

private theorem ok_root_9_8_5_b8_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.r.r.v).add T3_9.l.l.v).add T4_8.l.l.v).add T5_5.l.r.v) T1_5.l.r T2_8.r.r T3_9.l.l T4_8.l.l T5_5.l.r suffix10552 = some suffix10553 := by decide +kernel

private theorem ok_root_9_8_5_b8_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.r.r.v).add T3_9.l.l.v).add T4_8.l.r.v).add T5_5.l.l.v) T1_5.l.r T2_8.r.r T3_9.l.l T4_8.l.r T5_5.l.l suffix10553 = some suffix10554 := by decide +kernel

private theorem ok_root_9_8_5_b8_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.r.r.v).add T3_9.l.l.v).add T4_8.l.r.v).add T5_5.l.r.v) T1_5.l.r T2_8.r.r T3_9.l.l T4_8.l.r T5_5.l.r suffix10554 = some suffix10555 := by decide +kernel

private theorem ok_root_9_8_5_b8_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.r.r.v).add T3_9.l.r.v).add T4_8.l.l.v).add T5_5.l.l.v) T1_5.l.r T2_8.r.r T3_9.l.r T4_8.l.l T5_5.l.l suffix10555 = some suffix10581 := by decide +kernel

private theorem ok_root_9_8_5_b8_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.r.r.v).add T3_9.l.r.v).add T4_8.l.l.v).add T5_5.l.r.v) T1_5.l.r T2_8.r.r T3_9.l.r T4_8.l.l T5_5.l.r suffix10581 = some suffix10582 := by decide +kernel

private theorem ok_root_9_8_5_b8_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.r.r.v).add T3_9.l.r.v).add T4_8.l.r.v).add T5_5.l.l.v) T1_5.l.r T2_8.r.r T3_9.l.r T4_8.l.r T5_5.l.l suffix10582 = some suffix10609 := by decide +kernel

private theorem ok_root_9_8_5_b8_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.r.r.v).add T3_9.l.r.v).add T4_8.l.r.v).add T5_5.l.r.v) T1_5.l.r T2_8.r.r T3_9.l.r T4_8.l.r T5_5.l.r suffix10609 = some suffix10610 := by decide +kernel

private theorem ok_root_9_8_5_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_8.r.v).add T3_9.l.v).add T4_8.l.v).add T5_5.l.v) T1_5.l T2_8.r T3_9.l T4_8.l T5_5.l suffix10195 = some suffix10610 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_5.l T2_8.r T3_9.l T4_8.l T5_5.l suffix10196 = some suffix10610
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10386)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10360)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10260)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10230)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10229)
            · exact ok_root_9_8_5_b8_b0
            · exact ok_root_9_8_5_b8_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10259)
            · exact ok_root_9_8_5_b8_b2
            · exact ok_root_9_8_5_b8_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10294)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10293)
            · exact ok_root_9_8_5_b8_b4
            · exact ok_root_9_8_5_b8_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10327)
            · exact ok_root_9_8_5_b8_b6
            · exact ok_root_9_8_5_b8_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10364)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10362)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10361)
            · exact ok_root_9_8_5_b8_b8
            · exact ok_root_9_8_5_b8_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10363)
            · exact ok_root_9_8_5_b8_b10
            · exact ok_root_9_8_5_b8_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10366)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10365)
            · exact ok_root_9_8_5_b8_b12
            · exact ok_root_9_8_5_b8_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10385)
            · exact ok_root_9_8_5_b8_b14
            · exact ok_root_9_8_5_b8_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10551)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10451)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10420)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10419)
            · exact ok_root_9_8_5_b8_b16
            · exact ok_root_9_8_5_b8_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10450)
            · exact ok_root_9_8_5_b8_b18
            · exact ok_root_9_8_5_b8_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10485)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10484)
            · exact ok_root_9_8_5_b8_b20
            · exact ok_root_9_8_5_b8_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10518)
            · exact ok_root_9_8_5_b8_b22
            · exact ok_root_9_8_5_b8_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10555)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10553)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10552)
            · exact ok_root_9_8_5_b8_b24
            · exact ok_root_9_8_5_b8_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10554)
            · exact ok_root_9_8_5_b8_b26
            · exact ok_root_9_8_5_b8_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10582)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10581)
            · exact ok_root_9_8_5_b8_b28
            · exact ok_root_9_8_5_b8_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10609)
            · exact ok_root_9_8_5_b8_b30
            · exact ok_root_9_8_5_b8_b31

private theorem ok_root_9_8_5_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_8.r.v).add T3_9.l.v).add T4_8.l.v).add T5_5.r.v) T1_5.l T2_8.r T3_9.l T4_8.l T5_5.r suffix10610 = some suffix10629 := by decide +kernel

private theorem ok_root_9_8_5_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_8.r.v).add T3_9.l.v).add T4_8.r.v).add T5_5.l.v) T1_5.l T2_8.r T3_9.l T4_8.r T5_5.l suffix10629 = some suffix10734 := by decide +kernel

private theorem ok_root_9_8_5_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_8.r.v).add T3_9.l.v).add T4_8.r.v).add T5_5.r.v) T1_5.l T2_8.r T3_9.l T4_8.r T5_5.r suffix10734 = some suffix10750 := by decide +kernel

private theorem ok_root_9_8_5_b12_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.r.l.v).add T3_9.r.l.v).add T4_8.l.l.v).add T5_5.l.l.v) T1_5.l.l T2_8.r.l T3_9.r.l T4_8.l.l T5_5.l.l suffix10751 = some suffix10784 := by decide +kernel

private theorem ok_root_9_8_5_b12_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.r.l.v).add T3_9.r.l.v).add T4_8.l.l.v).add T5_5.l.r.v) T1_5.l.l T2_8.r.l T3_9.r.l T4_8.l.l T5_5.l.r suffix10784 = some suffix10785 := by decide +kernel

private theorem ok_root_9_8_5_b12_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.r.l.v).add T3_9.r.l.v).add T4_8.l.r.v).add T5_5.l.l.v) T1_5.l.l T2_8.r.l T3_9.r.l T4_8.l.r T5_5.l.l suffix10785 = some suffix10818 := by decide +kernel

private theorem ok_root_9_8_5_b12_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.r.l.v).add T3_9.r.l.v).add T4_8.l.r.v).add T5_5.l.r.v) T1_5.l.l T2_8.r.l T3_9.r.l T4_8.l.r T5_5.l.r suffix10818 = some suffix10851 := by decide +kernel

private theorem ok_root_9_8_5_b12_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.r.l.v).add T3_9.r.r.v).add T4_8.l.l.v).add T5_5.l.l.v) T1_5.l.l T2_8.r.l T3_9.r.r T4_8.l.l T5_5.l.l suffix10851 = some suffix10852 := by decide +kernel

private theorem ok_root_9_8_5_b12_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.r.l.v).add T3_9.r.r.v).add T4_8.l.l.v).add T5_5.l.r.v) T1_5.l.l T2_8.r.l T3_9.r.r T4_8.l.l T5_5.l.r suffix10852 = some suffix10853 := by decide +kernel

private theorem ok_root_9_8_5_b12_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.r.l.v).add T3_9.r.r.v).add T4_8.l.r.v).add T5_5.l.l.v) T1_5.l.l T2_8.r.l T3_9.r.r T4_8.l.r T5_5.l.l suffix10853 = some suffix10884 := by decide +kernel

private theorem ok_root_9_8_5_b12_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.r.l.v).add T3_9.r.r.v).add T4_8.l.r.v).add T5_5.l.r.v) T1_5.l.l T2_8.r.l T3_9.r.r T4_8.l.r T5_5.l.r suffix10884 = some suffix10910 := by decide +kernel

private theorem ok_root_9_8_5_b12_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.r.r.v).add T3_9.r.l.v).add T4_8.l.l.v).add T5_5.l.l.v) T1_5.l.l T2_8.r.r T3_9.r.l T4_8.l.l T5_5.l.l suffix10910 = some suffix10911 := by decide +kernel

private theorem ok_root_9_8_5_b12_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.r.r.v).add T3_9.r.l.v).add T4_8.l.l.v).add T5_5.l.r.v) T1_5.l.l T2_8.r.r T3_9.r.l T4_8.l.l T5_5.l.r suffix10911 = some suffix10912 := by decide +kernel

private theorem ok_root_9_8_5_b12_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.r.r.v).add T3_9.r.l.v).add T4_8.l.r.v).add T5_5.l.l.v) T1_5.l.l T2_8.r.r T3_9.r.l T4_8.l.r T5_5.l.l suffix10912 = some suffix10913 := by decide +kernel

private theorem ok_root_9_8_5_b12_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.r.r.v).add T3_9.r.l.v).add T4_8.l.r.v).add T5_5.l.r.v) T1_5.l.l T2_8.r.r T3_9.r.l T4_8.l.r T5_5.l.r suffix10913 = some suffix10914 := by decide +kernel

private theorem ok_root_9_8_5_b12_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.r.r.v).add T3_9.r.r.v).add T4_8.l.l.v).add T5_5.l.l.v) T1_5.l.l T2_8.r.r T3_9.r.r T4_8.l.l T5_5.l.l suffix10914 = some suffix10915 := by decide +kernel

private theorem ok_root_9_8_5_b12_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.r.r.v).add T3_9.r.r.v).add T4_8.l.l.v).add T5_5.l.r.v) T1_5.l.l T2_8.r.r T3_9.r.r T4_8.l.l T5_5.l.r suffix10915 = some suffix10916 := by decide +kernel

private theorem ok_root_9_8_5_b12_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.r.r.v).add T3_9.r.r.v).add T4_8.l.r.v).add T5_5.l.l.v) T1_5.l.l T2_8.r.r T3_9.r.r T4_8.l.r T5_5.l.l suffix10916 = some suffix10917 := by decide +kernel

private theorem ok_root_9_8_5_b12_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.r.r.v).add T3_9.r.r.v).add T4_8.l.r.v).add T5_5.l.r.v) T1_5.l.l T2_8.r.r T3_9.r.r T4_8.l.r T5_5.l.r suffix10917 = some suffix10918 := by decide +kernel

private theorem ok_root_9_8_5_b12_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.r.l.v).add T3_9.r.l.v).add T4_8.l.l.v).add T5_5.l.l.v) T1_5.l.r T2_8.r.l T3_9.r.l T4_8.l.l T5_5.l.l suffix10918 = some suffix10951 := by decide +kernel

private theorem ok_root_9_8_5_b12_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.r.l.v).add T3_9.r.l.v).add T4_8.l.l.v).add T5_5.l.r.v) T1_5.l.r T2_8.r.l T3_9.r.l T4_8.l.l T5_5.l.r suffix10951 = some suffix10952 := by decide +kernel

private theorem ok_root_9_8_5_b12_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.r.l.v).add T3_9.r.l.v).add T4_8.l.r.v).add T5_5.l.l.v) T1_5.l.r T2_8.r.l T3_9.r.l T4_8.l.r T5_5.l.l suffix10952 = some suffix10985 := by decide +kernel

private theorem ok_root_9_8_5_b12_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.r.l.v).add T3_9.r.l.v).add T4_8.l.r.v).add T5_5.l.r.v) T1_5.l.r T2_8.r.l T3_9.r.l T4_8.l.r T5_5.l.r suffix10985 = some suffix11018 := by decide +kernel

private theorem ok_root_9_8_5_b12_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.r.l.v).add T3_9.r.r.v).add T4_8.l.l.v).add T5_5.l.l.v) T1_5.l.r T2_8.r.l T3_9.r.r T4_8.l.l T5_5.l.l suffix11018 = some suffix11019 := by decide +kernel

private theorem ok_root_9_8_5_b12_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.r.l.v).add T3_9.r.r.v).add T4_8.l.l.v).add T5_5.l.r.v) T1_5.l.r T2_8.r.l T3_9.r.r T4_8.l.l T5_5.l.r suffix11019 = some suffix11020 := by decide +kernel

private theorem ok_root_9_8_5_b12_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.r.l.v).add T3_9.r.r.v).add T4_8.l.r.v).add T5_5.l.l.v) T1_5.l.r T2_8.r.l T3_9.r.r T4_8.l.r T5_5.l.l suffix11020 = some suffix11053 := by decide +kernel

private theorem ok_root_9_8_5_b12_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.r.l.v).add T3_9.r.r.v).add T4_8.l.r.v).add T5_5.l.r.v) T1_5.l.r T2_8.r.l T3_9.r.r T4_8.l.r T5_5.l.r suffix11053 = some suffix11054 := by decide +kernel

private theorem ok_root_9_8_5_b12_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.r.r.v).add T3_9.r.l.v).add T4_8.l.l.v).add T5_5.l.l.v) T1_5.l.r T2_8.r.r T3_9.r.l T4_8.l.l T5_5.l.l suffix11054 = some suffix11074 := by decide +kernel

private theorem ok_root_9_8_5_b12_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.r.r.v).add T3_9.r.l.v).add T4_8.l.l.v).add T5_5.l.r.v) T1_5.l.r T2_8.r.r T3_9.r.l T4_8.l.l T5_5.l.r suffix11074 = some suffix11075 := by decide +kernel

private theorem ok_root_9_8_5_b12_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.r.r.v).add T3_9.r.l.v).add T4_8.l.r.v).add T5_5.l.l.v) T1_5.l.r T2_8.r.r T3_9.r.l T4_8.l.r T5_5.l.l suffix11075 = some suffix11108 := by decide +kernel

private theorem ok_root_9_8_5_b12_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.r.r.v).add T3_9.r.l.v).add T4_8.l.r.v).add T5_5.l.r.v) T1_5.l.r T2_8.r.r T3_9.r.l T4_8.l.r T5_5.l.r suffix11108 = some suffix11109 := by decide +kernel

private theorem ok_root_9_8_5_b12_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.r.r.v).add T3_9.r.r.v).add T4_8.l.l.v).add T5_5.l.l.v) T1_5.l.r T2_8.r.r T3_9.r.r T4_8.l.l T5_5.l.l suffix11109 = some suffix11110 := by decide +kernel

private theorem ok_root_9_8_5_b12_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.r.r.v).add T3_9.r.r.v).add T4_8.l.l.v).add T5_5.l.r.v) T1_5.l.r T2_8.r.r T3_9.r.r T4_8.l.l T5_5.l.r suffix11110 = some suffix11111 := by decide +kernel

private theorem ok_root_9_8_5_b12_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.r.r.v).add T3_9.r.r.v).add T4_8.l.r.v).add T5_5.l.l.v) T1_5.l.r T2_8.r.r T3_9.r.r T4_8.l.r T5_5.l.l suffix11111 = some suffix11139 := by decide +kernel

private theorem ok_root_9_8_5_b12_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.r.r.v).add T3_9.r.r.v).add T4_8.l.r.v).add T5_5.l.r.v) T1_5.l.r T2_8.r.r T3_9.r.r T4_8.l.r T5_5.l.r suffix11139 = some suffix11140 := by decide +kernel

private theorem ok_root_9_8_5_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_8.r.v).add T3_9.r.v).add T4_8.l.v).add T5_5.l.v) T1_5.l T2_8.r T3_9.r T4_8.l T5_5.l suffix10750 = some suffix11140 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_5.l T2_8.r T3_9.r T4_8.l T5_5.l suffix10751 = some suffix11140
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10918)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10910)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10851)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10785)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10784)
            · exact ok_root_9_8_5_b12_b0
            · exact ok_root_9_8_5_b12_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10818)
            · exact ok_root_9_8_5_b12_b2
            · exact ok_root_9_8_5_b12_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10853)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10852)
            · exact ok_root_9_8_5_b12_b4
            · exact ok_root_9_8_5_b12_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10884)
            · exact ok_root_9_8_5_b12_b6
            · exact ok_root_9_8_5_b12_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10914)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10912)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10911)
            · exact ok_root_9_8_5_b12_b8
            · exact ok_root_9_8_5_b12_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10913)
            · exact ok_root_9_8_5_b12_b10
            · exact ok_root_9_8_5_b12_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10916)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10915)
            · exact ok_root_9_8_5_b12_b12
            · exact ok_root_9_8_5_b12_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10917)
            · exact ok_root_9_8_5_b12_b14
            · exact ok_root_9_8_5_b12_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11054)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11018)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10952)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10951)
            · exact ok_root_9_8_5_b12_b16
            · exact ok_root_9_8_5_b12_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10985)
            · exact ok_root_9_8_5_b12_b18
            · exact ok_root_9_8_5_b12_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11020)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11019)
            · exact ok_root_9_8_5_b12_b20
            · exact ok_root_9_8_5_b12_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11053)
            · exact ok_root_9_8_5_b12_b22
            · exact ok_root_9_8_5_b12_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11109)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11075)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11074)
            · exact ok_root_9_8_5_b12_b24
            · exact ok_root_9_8_5_b12_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11108)
            · exact ok_root_9_8_5_b12_b26
            · exact ok_root_9_8_5_b12_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11111)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11110)
            · exact ok_root_9_8_5_b12_b28
            · exact ok_root_9_8_5_b12_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11139)
            · exact ok_root_9_8_5_b12_b30
            · exact ok_root_9_8_5_b12_b31

private theorem ok_root_9_8_5_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_8.r.v).add T3_9.r.v).add T4_8.l.v).add T5_5.r.v) T1_5.l T2_8.r T3_9.r T4_8.l T5_5.r suffix11140 = some suffix11157 := by decide +kernel

private theorem ok_root_9_8_5_b14_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.r.l.v).add T3_9.r.l.v).add T4_8.r.l.v).add T5_5.l.l.v) T1_5.l.l T2_8.r.l T3_9.r.l T4_8.r.l T5_5.l.l suffix11158 = some suffix11191 := by decide +kernel

private theorem ok_root_9_8_5_b14_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.r.l.v).add T3_9.r.l.v).add T4_8.r.l.v).add T5_5.l.r.v) T1_5.l.l T2_8.r.l T3_9.r.l T4_8.r.l T5_5.l.r suffix11191 = some suffix11224 := by decide +kernel

private theorem ok_root_9_8_5_b14_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.r.l.v).add T3_9.r.l.v).add T4_8.r.r.v).add T5_5.l.l.v) T1_5.l.l T2_8.r.l T3_9.r.l T4_8.r.r T5_5.l.l suffix11224 = some suffix11238 := by decide +kernel

private theorem ok_root_9_8_5_b14_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.r.l.v).add T3_9.r.l.v).add T4_8.r.r.v).add T5_5.l.r.v) T1_5.l.l T2_8.r.l T3_9.r.l T4_8.r.r T5_5.l.r suffix11238 = some suffix11264 := by decide +kernel

private theorem ok_root_9_8_5_b14_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.r.l.v).add T3_9.r.r.v).add T4_8.r.l.v).add T5_5.l.l.v) T1_5.l.l T2_8.r.l T3_9.r.r T4_8.r.l T5_5.l.l suffix11264 = some suffix11296 := by decide +kernel

private theorem ok_root_9_8_5_b14_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.r.l.v).add T3_9.r.r.v).add T4_8.r.l.v).add T5_5.l.r.v) T1_5.l.l T2_8.r.l T3_9.r.r T4_8.r.l T5_5.l.r suffix11296 = some suffix11329 := by decide +kernel

private theorem ok_root_9_8_5_b14_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.r.l.v).add T3_9.r.r.v).add T4_8.r.r.v).add T5_5.l.l.v) T1_5.l.l T2_8.r.l T3_9.r.r T4_8.r.r T5_5.l.l suffix11329 = some suffix11330 := by decide +kernel

private theorem ok_root_9_8_5_b14_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.r.l.v).add T3_9.r.r.v).add T4_8.r.r.v).add T5_5.l.r.v) T1_5.l.l T2_8.r.l T3_9.r.r T4_8.r.r T5_5.l.r suffix11330 = some suffix11362 := by decide +kernel

private theorem ok_root_9_8_5_b14_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.r.r.v).add T3_9.r.l.v).add T4_8.r.l.v).add T5_5.l.l.v) T1_5.l.l T2_8.r.r T3_9.r.l T4_8.r.l T5_5.l.l suffix11362 = some suffix11376 := by decide +kernel

private theorem ok_root_9_8_5_b14_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.r.r.v).add T3_9.r.l.v).add T4_8.r.l.v).add T5_5.l.r.v) T1_5.l.l T2_8.r.r T3_9.r.l T4_8.r.l T5_5.l.r suffix11376 = some suffix11377 := by decide +kernel

private theorem ok_root_9_8_5_b14_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.r.r.v).add T3_9.r.l.v).add T4_8.r.r.v).add T5_5.l.l.v) T1_5.l.l T2_8.r.r T3_9.r.l T4_8.r.r T5_5.l.l suffix11377 = some suffix11378 := by decide +kernel

private theorem ok_root_9_8_5_b14_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.r.r.v).add T3_9.r.l.v).add T4_8.r.r.v).add T5_5.l.r.v) T1_5.l.l T2_8.r.r T3_9.r.l T4_8.r.r T5_5.l.r suffix11378 = some suffix11379 := by decide +kernel

private theorem ok_root_9_8_5_b14_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.r.r.v).add T3_9.r.r.v).add T4_8.r.l.v).add T5_5.l.l.v) T1_5.l.l T2_8.r.r T3_9.r.r T4_8.r.l T5_5.l.l suffix11379 = some suffix11380 := by decide +kernel

private theorem ok_root_9_8_5_b14_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.r.r.v).add T3_9.r.r.v).add T4_8.r.l.v).add T5_5.l.r.v) T1_5.l.l T2_8.r.r T3_9.r.r T4_8.r.l T5_5.l.r suffix11380 = some suffix11381 := by decide +kernel

private theorem ok_root_9_8_5_b14_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.r.r.v).add T3_9.r.r.v).add T4_8.r.r.v).add T5_5.l.l.v) T1_5.l.l T2_8.r.r T3_9.r.r T4_8.r.r T5_5.l.l suffix11381 = some suffix11382 := by decide +kernel

private theorem ok_root_9_8_5_b14_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.r.r.v).add T3_9.r.r.v).add T4_8.r.r.v).add T5_5.l.r.v) T1_5.l.l T2_8.r.r T3_9.r.r T4_8.r.r T5_5.l.r suffix11382 = some suffix11383 := by decide +kernel

private theorem ok_root_9_8_5_b14_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.r.l.v).add T3_9.r.l.v).add T4_8.r.l.v).add T5_5.l.l.v) T1_5.l.r T2_8.r.l T3_9.r.l T4_8.r.l T5_5.l.l suffix11383 = some suffix11416 := by decide +kernel

private theorem ok_root_9_8_5_b14_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.r.l.v).add T3_9.r.l.v).add T4_8.r.l.v).add T5_5.l.r.v) T1_5.l.r T2_8.r.l T3_9.r.l T4_8.r.l T5_5.l.r suffix11416 = some suffix11449 := by decide +kernel

private theorem ok_root_9_8_5_b14_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.r.l.v).add T3_9.r.l.v).add T4_8.r.r.v).add T5_5.l.l.v) T1_5.l.r T2_8.r.l T3_9.r.l T4_8.r.r T5_5.l.l suffix11449 = some suffix11450 := by decide +kernel

private theorem ok_root_9_8_5_b14_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.r.l.v).add T3_9.r.l.v).add T4_8.r.r.v).add T5_5.l.r.v) T1_5.l.r T2_8.r.l T3_9.r.l T4_8.r.r T5_5.l.r suffix11450 = some suffix11451 := by decide +kernel

private theorem ok_root_9_8_5_b14_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.r.l.v).add T3_9.r.r.v).add T4_8.r.l.v).add T5_5.l.l.v) T1_5.l.r T2_8.r.l T3_9.r.r T4_8.r.l T5_5.l.l suffix11451 = some suffix11484 := by decide +kernel

private theorem ok_root_9_8_5_b14_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.r.l.v).add T3_9.r.r.v).add T4_8.r.l.v).add T5_5.l.r.v) T1_5.l.r T2_8.r.l T3_9.r.r T4_8.r.l T5_5.l.r suffix11484 = some suffix11485 := by decide +kernel

private theorem ok_root_9_8_5_b14_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.r.l.v).add T3_9.r.r.v).add T4_8.r.r.v).add T5_5.l.l.v) T1_5.l.r T2_8.r.l T3_9.r.r T4_8.r.r T5_5.l.l suffix11485 = some suffix11486 := by decide +kernel

private theorem ok_root_9_8_5_b14_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.r.l.v).add T3_9.r.r.v).add T4_8.r.r.v).add T5_5.l.r.v) T1_5.l.r T2_8.r.l T3_9.r.r T4_8.r.r T5_5.l.r suffix11486 = some suffix11487 := by decide +kernel

private theorem ok_root_9_8_5_b14_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.r.r.v).add T3_9.r.l.v).add T4_8.r.l.v).add T5_5.l.l.v) T1_5.l.r T2_8.r.r T3_9.r.l T4_8.r.l T5_5.l.l suffix11487 = some suffix11513 := by decide +kernel

private theorem ok_root_9_8_5_b14_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.r.r.v).add T3_9.r.l.v).add T4_8.r.l.v).add T5_5.l.r.v) T1_5.l.r T2_8.r.r T3_9.r.l T4_8.r.l T5_5.l.r suffix11513 = some suffix11514 := by decide +kernel

private theorem ok_root_9_8_5_b14_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.r.r.v).add T3_9.r.l.v).add T4_8.r.r.v).add T5_5.l.l.v) T1_5.l.r T2_8.r.r T3_9.r.l T4_8.r.r T5_5.l.l suffix11514 = some suffix11515 := by decide +kernel

private theorem ok_root_9_8_5_b14_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.r.r.v).add T3_9.r.l.v).add T4_8.r.r.v).add T5_5.l.r.v) T1_5.l.r T2_8.r.r T3_9.r.l T4_8.r.r T5_5.l.r suffix11515 = some suffix11516 := by decide +kernel

private theorem ok_root_9_8_5_b14_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.r.r.v).add T3_9.r.r.v).add T4_8.r.l.v).add T5_5.l.l.v) T1_5.l.r T2_8.r.r T3_9.r.r T4_8.r.l T5_5.l.l suffix11516 = some suffix11548 := by decide +kernel

private theorem ok_root_9_8_5_b14_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.r.r.v).add T3_9.r.r.v).add T4_8.r.l.v).add T5_5.l.r.v) T1_5.l.r T2_8.r.r T3_9.r.r T4_8.r.l T5_5.l.r suffix11548 = some suffix11549 := by decide +kernel

private theorem ok_root_9_8_5_b14_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.r.r.v).add T3_9.r.r.v).add T4_8.r.r.v).add T5_5.l.l.v) T1_5.l.r T2_8.r.r T3_9.r.r T4_8.r.r T5_5.l.l suffix11549 = some suffix11550 := by decide +kernel

private theorem ok_root_9_8_5_b14_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.r.r.v).add T3_9.r.r.v).add T4_8.r.r.v).add T5_5.l.r.v) T1_5.l.r T2_8.r.r T3_9.r.r T4_8.r.r T5_5.l.r suffix11550 = some suffix11551 := by decide +kernel

private theorem ok_root_9_8_5_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_8.r.v).add T3_9.r.v).add T4_8.r.v).add T5_5.l.v) T1_5.l T2_8.r T3_9.r T4_8.r T5_5.l suffix11157 = some suffix11551 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_5.l T2_8.r T3_9.r T4_8.r T5_5.l suffix11158 = some suffix11551
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11383)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11362)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11264)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11224)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11191)
            · exact ok_root_9_8_5_b14_b0
            · exact ok_root_9_8_5_b14_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11238)
            · exact ok_root_9_8_5_b14_b2
            · exact ok_root_9_8_5_b14_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11329)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11296)
            · exact ok_root_9_8_5_b14_b4
            · exact ok_root_9_8_5_b14_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11330)
            · exact ok_root_9_8_5_b14_b6
            · exact ok_root_9_8_5_b14_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11379)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11377)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11376)
            · exact ok_root_9_8_5_b14_b8
            · exact ok_root_9_8_5_b14_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11378)
            · exact ok_root_9_8_5_b14_b10
            · exact ok_root_9_8_5_b14_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11381)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11380)
            · exact ok_root_9_8_5_b14_b12
            · exact ok_root_9_8_5_b14_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11382)
            · exact ok_root_9_8_5_b14_b14
            · exact ok_root_9_8_5_b14_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11487)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11451)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11449)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11416)
            · exact ok_root_9_8_5_b14_b16
            · exact ok_root_9_8_5_b14_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11450)
            · exact ok_root_9_8_5_b14_b18
            · exact ok_root_9_8_5_b14_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11485)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11484)
            · exact ok_root_9_8_5_b14_b20
            · exact ok_root_9_8_5_b14_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11486)
            · exact ok_root_9_8_5_b14_b22
            · exact ok_root_9_8_5_b14_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11516)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11514)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11513)
            · exact ok_root_9_8_5_b14_b24
            · exact ok_root_9_8_5_b14_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11515)
            · exact ok_root_9_8_5_b14_b26
            · exact ok_root_9_8_5_b14_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11549)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11548)
            · exact ok_root_9_8_5_b14_b28
            · exact ok_root_9_8_5_b14_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11550)
            · exact ok_root_9_8_5_b14_b30
            · exact ok_root_9_8_5_b14_b31

private theorem ok_root_9_8_5_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_8.r.v).add T3_9.r.v).add T4_8.r.v).add T5_5.r.v) T1_5.l T2_8.r T3_9.r T4_8.r T5_5.r suffix11551 = some suffix11584 := by decide +kernel

private theorem ok_root_9_8_5_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_8.l.v).add T3_9.l.v).add T4_8.l.v).add T5_5.l.v) T1_5.r T2_8.l T3_9.l T4_8.l T5_5.l suffix11584 = some suffix11680 := by decide +kernel

private theorem ok_root_9_8_5_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_8.l.v).add T3_9.l.v).add T4_8.l.v).add T5_5.r.v) T1_5.r T2_8.l T3_9.l T4_8.l T5_5.r suffix11680 = some suffix11681 := by decide +kernel

private theorem ok_root_9_8_5_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_8.l.v).add T3_9.l.v).add T4_8.r.v).add T5_5.l.v) T1_5.r T2_8.l T3_9.l T4_8.r T5_5.l suffix11681 = some suffix11700 := by decide +kernel

private theorem ok_root_9_8_5_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_8.l.v).add T3_9.l.v).add T4_8.r.v).add T5_5.r.v) T1_5.r T2_8.l T3_9.l T4_8.r T5_5.r suffix11700 = some suffix11701 := by decide +kernel

private theorem ok_root_9_8_5_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_8.l.v).add T3_9.r.v).add T4_8.l.v).add T5_5.l.v) T1_5.r T2_8.l T3_9.r T4_8.l T5_5.l suffix11701 = some suffix11718 := by decide +kernel

private theorem ok_root_9_8_5_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_8.l.v).add T3_9.r.v).add T4_8.l.v).add T5_5.r.v) T1_5.r T2_8.l T3_9.r T4_8.l T5_5.r suffix11718 = some suffix11719 := by decide +kernel

private theorem ok_root_9_8_5_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_8.l.v).add T3_9.r.v).add T4_8.r.v).add T5_5.l.v) T1_5.r T2_8.l T3_9.r T4_8.r T5_5.l suffix11719 = some suffix11736 := by decide +kernel

private theorem ok_root_9_8_5_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_8.l.v).add T3_9.r.v).add T4_8.r.v).add T5_5.r.v) T1_5.r T2_8.l T3_9.r T4_8.r T5_5.r suffix11736 = some suffix11737 := by decide +kernel

private theorem ok_root_9_8_5_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_8.r.v).add T3_9.l.v).add T4_8.l.v).add T5_5.l.v) T1_5.r T2_8.r T3_9.l T4_8.l T5_5.l suffix11737 = some suffix11874 := by decide +kernel

private theorem ok_root_9_8_5_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_8.r.v).add T3_9.l.v).add T4_8.l.v).add T5_5.r.v) T1_5.r T2_8.r T3_9.l T4_8.l T5_5.r suffix11874 = some suffix11875 := by decide +kernel

private theorem ok_root_9_8_5_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_8.r.v).add T3_9.l.v).add T4_8.r.v).add T5_5.l.v) T1_5.r T2_8.r T3_9.l T4_8.r T5_5.l suffix11875 = some suffix11891 := by decide +kernel

private theorem ok_root_9_8_5_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_8.r.v).add T3_9.l.v).add T4_8.r.v).add T5_5.r.v) T1_5.r T2_8.r T3_9.l T4_8.r T5_5.r suffix11891 = some suffix11892 := by decide +kernel

private theorem ok_root_9_8_5_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_8.r.v).add T3_9.r.v).add T4_8.l.v).add T5_5.l.v) T1_5.r T2_8.r T3_9.r T4_8.l T5_5.l suffix11892 = some suffix12085 := by decide +kernel

private theorem ok_root_9_8_5_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_8.r.v).add T3_9.r.v).add T4_8.l.v).add T5_5.r.v) T1_5.r T2_8.r T3_9.r T4_8.l T5_5.r suffix12085 = some suffix12086 := by decide +kernel

private theorem ok_root_9_8_5_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_8.r.v).add T3_9.r.v).add T4_8.r.v).add T5_5.l.v) T1_5.r T2_8.r T3_9.r T4_8.r T5_5.l suffix12086 = some suffix12119 := by decide +kernel

private theorem ok_root_9_8_5_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_8.r.v).add T3_9.r.v).add T4_8.r.v).add T5_5.r.v) T1_5.r T2_8.r T3_9.r T4_8.r T5_5.r suffix12119 = some suffix12120 := by decide +kernel

private theorem ok_root_9_8_5 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_5.v).add T2_8.v).add T3_9.v).add T4_8.v).add T5_5.v) T1_5 T2_8 T3_9 T4_8 T5_5 suffix7601 = some suffix12120 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_5 T2_8 T3_9 T4_8 T5_5 suffix7602 = some suffix12120
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11584)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10195)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9083)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8531)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8435)
            · exact ok_root_9_8_5_b0
            · exact ok_root_9_8_5_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8946)
            · exact ok_root_9_8_5_b2
            · exact ok_root_9_8_5_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9612)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9595)
            · exact ok_root_9_8_5_b4
            · exact ok_root_9_8_5_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10002)
            · exact ok_root_9_8_5_b6
            · exact ok_root_9_8_5_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10750)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10629)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10610)
            · exact ok_root_9_8_5_b8
            · exact ok_root_9_8_5_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10734)
            · exact ok_root_9_8_5_b10
            · exact ok_root_9_8_5_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11157)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11140)
            · exact ok_root_9_8_5_b12
            · exact ok_root_9_8_5_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11551)
            · exact ok_root_9_8_5_b14
            · exact ok_root_9_8_5_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11737)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11701)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11681)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11680)
            · exact ok_root_9_8_5_b16
            · exact ok_root_9_8_5_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11700)
            · exact ok_root_9_8_5_b18
            · exact ok_root_9_8_5_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11719)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11718)
            · exact ok_root_9_8_5_b20
            · exact ok_root_9_8_5_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11736)
            · exact ok_root_9_8_5_b22
            · exact ok_root_9_8_5_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11892)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11875)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11874)
            · exact ok_root_9_8_5_b24
            · exact ok_root_9_8_5_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11891)
            · exact ok_root_9_8_5_b26
            · exact ok_root_9_8_5_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12086)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12085)
            · exact ok_root_9_8_5_b28
            · exact ok_root_9_8_5_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12119)
            · exact ok_root_9_8_5_b30
            · exact ok_root_9_8_5_b31

private theorem ok_root_9_8_6 : run_root_9_8 T5_6 suffix12120 = some suffix12134 := by decide +kernel

private theorem ok_root_9_8_7 : run_root_9_8 T5_7 suffix12134 = some suffix12134 := by decide +kernel

private theorem ok_root_9_8_8 : run_root_9_8 T5_8 suffix12134 = some suffix12134 := by decide +kernel

private theorem ok_root_9_8_9 : run_root_9_8 T5_9 suffix12134 = some suffix12134 := by decide +kernel

private theorem ok_root_9_8_10 : run_root_9_8 T5_10 suffix12134 = some suffix12134 := by decide +kernel

private theorem ok_root_9_8_11 : run_root_9_8 T5_11 suffix12134 = some suffix12134 := by decide +kernel

private theorem ok_root_9_8 : run_root_9 T4_8 suffix5567 = some suffix12134 := by
  have h12 : allH [] run_root_9_8 suffix12134 = some suffix12134 := rfl
  have h11 := prepend (f := run_root_9_8) ok_root_9_8_11 h12
  have h10 := prepend (f := run_root_9_8) ok_root_9_8_10 h11
  have h9 := prepend (f := run_root_9_8) ok_root_9_8_9 h10
  have h8 := prepend (f := run_root_9_8) ok_root_9_8_8 h9
  have h7 := prepend (f := run_root_9_8) ok_root_9_8_7 h8
  have h6 := prepend (f := run_root_9_8) ok_root_9_8_6 h7
  have h5 := prepend (f := run_root_9_8) ok_root_9_8_5 h6
  have h4 := prepend (f := run_root_9_8) ok_root_9_8_4 h5
  have h3 := prepend (f := run_root_9_8) ok_root_9_8_3 h4
  have h2 := prepend (f := run_root_9_8) ok_root_9_8_2 h3
  have h1 := prepend (f := run_root_9_8) ok_root_9_8_1 h2
  have h0 := prepend (f := run_root_9_8) ok_root_9_8_0 h1
  exact h0

private theorem ok_root_9_9 : run_root_9 T4_9 suffix12134 = some suffix12221 := by decide +kernel

private theorem ok_root_9_10 : run_root_9 T4_10 suffix12221 = some suffix12223 := by decide +kernel

private theorem ok_root_9_11 : run_root_9 T4_11 suffix12223 = some suffix12223 := by decide +kernel

private theorem ok_root_9 : run_root T3_9 suffix3133 = some suffix12223 := by
  have h12 : allH [] run_root_9 suffix12223 = some suffix12223 := rfl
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

private theorem ok_root_10 : run_root T3_10 suffix12223 = some suffix12426 := by decide +kernel

private theorem ok_root_11 : run_root T3_11 suffix12426 = some suffix12432 := by decide +kernel

private theorem ok_root : top3L cfg t2cfg (leafLH labs2 labT2 408) ((cfg.W0.add T1_5.v).add T2_8.v) T1_5 T2_8 L3 L4 L5 suffix0 = some suffix12432 := by
  have h12 : allH [] run_root suffix12432 = some suffix12432 := rfl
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
theorem checked : subL cfg t2cfg (leafLH labs2 labT2 408) T1_5 T2_8 L3 L4 L5 hints = true :=
  congrArg Option.isSome ok_root

#print axioms checked
run_cmd do
  for ax in ← Lean.collectAxioms ``checked do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do throwError "unexpected axiom {ax}"

end NoFourMUBs.KernelAtlas.X.SC175.Replay05_08

namespace NoFourMUBs.KernelAtlas.X.SC175
open NoFourMUBs.KernelAtlas
theorem sub2_5_8 : subL cfg t2cfg (leafLH labs2 labT2 408) T1_5 T2_8 L3 L4 L5 hs_5_8 = true := by
  rw [Replay05_08.original]
  exact Replay05_08.checked
#print axioms sub2_5_8
run_cmd do
  for ax in ← Lean.collectAxioms ``sub2_5_8 do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"
end NoFourMUBs.KernelAtlas.X.SC175
