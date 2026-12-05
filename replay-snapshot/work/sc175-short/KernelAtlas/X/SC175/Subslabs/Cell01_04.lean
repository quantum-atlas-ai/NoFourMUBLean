import KernelAtlas.X.SC175.ReplaySteps
import KernelAtlas.X.SC175.L2Data
import KernelAtlas.X.SC175.HintData.Cell01_04
import KernelAtlas.Tangent2L
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay01_04
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

private theorem prepend {f : CT → List ℕ → Option (List ℕ)} {v : CT} {vs : List CT} {start next final : List ℕ}
    (first : f v start = some next) (rest : allH vs f next = some final) :
    allH (v::vs) f start = some final := by
  change (f v start).bind (allH vs f) = some final
  rw [first]
  exact rest

private noncomputable def run_root (v : CT) : List ℕ → Option (List ℕ) :=
  top4L cfg t2cfg (leafLH labs2 labT2 408) (((cfg.W0.add T1_1.v).add T2_4.v).add v.v) T1_1 T2_4 v L4 L5

private theorem ok_root_0 : run_root T3_0 suffix0 = some suffix13 := by decide +kernel

private theorem ok_root_1 : run_root T3_1 suffix13 = some suffix24 := by decide +kernel

private theorem ok_root_2 : run_root T3_2 suffix24 = some suffix31 := by decide +kernel

private theorem ok_root_3 : run_root T3_3 suffix31 = some suffix46 := by decide +kernel

private theorem ok_root_4 : run_root T3_4 suffix46 = some suffix83 := by decide +kernel

private theorem ok_root_5 : run_root T3_5 suffix83 = some suffix96 := by decide +kernel

private theorem ok_root_6 : run_root T3_6 suffix96 = some suffix98 := by decide +kernel

private theorem ok_root_7 : run_root T3_7 suffix98 = some suffix110 := by decide +kernel

private noncomputable def run_root_8 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_1.v).add T2_4.v).add T3_8.v).add v.v) T1_1 T2_4 T3_8 v L5

private theorem ok_root_8_0 : run_root_8 T4_0 suffix110 = some suffix110 := by decide +kernel

private theorem ok_root_8_1 : run_root_8 T4_1 suffix110 = some suffix110 := by decide +kernel

private theorem ok_root_8_2 : run_root_8 T4_2 suffix110 = some suffix123 := by decide +kernel

private noncomputable def run_root_8_3 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_1.v).add T2_4.v).add T3_8.v).add T4_3.v).add v.v) T1_1 T2_4 T3_8 T4_3 v

private theorem ok_root_8_3_0_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_4.l.v).add T3_8.l.v).add T4_3.l.v).add T5_0.l.v) T1_1.l T2_4.l T3_8.l T4_3.l T5_0.l suffix124 = some suffix145 := by decide +kernel

private theorem ok_root_8_3_0_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_4.l.v).add T3_8.l.v).add T4_3.l.v).add T5_0.r.v) T1_1.l T2_4.l T3_8.l T4_3.l T5_0.r suffix145 = some suffix210 := by decide +kernel

private theorem ok_root_8_3_0_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_4.l.v).add T3_8.l.v).add T4_3.r.v).add T5_0.l.v) T1_1.l T2_4.l T3_8.l T4_3.r T5_0.l suffix210 = some suffix215 := by decide +kernel

private theorem ok_root_8_3_0_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_4.l.v).add T3_8.l.v).add T4_3.r.v).add T5_0.r.v) T1_1.l T2_4.l T3_8.l T4_3.r T5_0.r suffix215 = some suffix284 := by decide +kernel

private theorem ok_root_8_3_0_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_4.l.v).add T3_8.r.v).add T4_3.l.v).add T5_0.l.v) T1_1.l T2_4.l T3_8.r T4_3.l T5_0.l suffix284 = some suffix402 := by decide +kernel

private theorem ok_root_8_3_0_b5_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.l.l.v).add T3_8.r.l.v).add T4_3.l.l.v).add T5_0.r.l.v) T1_1.l.l T2_4.l.l T3_8.r.l T4_3.l.l T5_0.r.l suffix403 = some suffix414 := by decide +kernel

private theorem ok_root_8_3_0_b5_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.l.l.v).add T3_8.r.l.v).add T4_3.l.l.v).add T5_0.r.r.v) T1_1.l.l T2_4.l.l T3_8.r.l T4_3.l.l T5_0.r.r suffix414 = some suffix415 := by decide +kernel

private theorem ok_root_8_3_0_b5_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.l.l.v).add T3_8.r.l.v).add T4_3.l.r.v).add T5_0.r.l.v) T1_1.l.l T2_4.l.l T3_8.r.l T4_3.l.r T5_0.r.l suffix415 = some suffix448 := by decide +kernel

private theorem ok_root_8_3_0_b5_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.l.l.v).add T3_8.r.l.v).add T4_3.l.r.v).add T5_0.r.r.v) T1_1.l.l T2_4.l.l T3_8.r.l T4_3.l.r T5_0.r.r suffix448 = some suffix479 := by decide +kernel

private theorem ok_root_8_3_0_b5_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.l.l.v).add T3_8.r.r.v).add T4_3.l.l.v).add T5_0.r.l.v) T1_1.l.l T2_4.l.l T3_8.r.r T4_3.l.l T5_0.r.l suffix479 = some suffix486 := by decide +kernel

private theorem ok_root_8_3_0_b5_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.l.l.v).add T3_8.r.r.v).add T4_3.l.l.v).add T5_0.r.r.v) T1_1.l.l T2_4.l.l T3_8.r.r T4_3.l.l T5_0.r.r suffix486 = some suffix487 := by decide +kernel

private theorem ok_root_8_3_0_b5_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.l.l.v).add T3_8.r.r.v).add T4_3.l.r.v).add T5_0.r.l.v) T1_1.l.l T2_4.l.l T3_8.r.r T4_3.l.r T5_0.r.l suffix487 = some suffix520 := by decide +kernel

private theorem ok_root_8_3_0_b5_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.l.l.v).add T3_8.r.r.v).add T4_3.l.r.v).add T5_0.r.r.v) T1_1.l.l T2_4.l.l T3_8.r.r T4_3.l.r T5_0.r.r suffix520 = some suffix553 := by decide +kernel

private theorem ok_root_8_3_0_b5_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.l.r.v).add T3_8.r.l.v).add T4_3.l.l.v).add T5_0.r.l.v) T1_1.l.l T2_4.l.r T3_8.r.l T4_3.l.l T5_0.r.l suffix553 = some suffix554 := by decide +kernel

private theorem ok_root_8_3_0_b5_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.l.r.v).add T3_8.r.l.v).add T4_3.l.l.v).add T5_0.r.r.v) T1_1.l.l T2_4.l.r T3_8.r.l T4_3.l.l T5_0.r.r suffix554 = some suffix554 := by decide +kernel

private theorem ok_root_8_3_0_b5_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.l.r.v).add T3_8.r.l.v).add T4_3.l.r.v).add T5_0.r.l.v) T1_1.l.l T2_4.l.r T3_8.r.l T4_3.l.r T5_0.r.l suffix554 = some suffix566 := by decide +kernel

private theorem ok_root_8_3_0_b5_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.l.r.v).add T3_8.r.l.v).add T4_3.l.r.v).add T5_0.r.r.v) T1_1.l.l T2_4.l.r T3_8.r.l T4_3.l.r T5_0.r.r suffix566 = some suffix567 := by decide +kernel

private theorem ok_root_8_3_0_b5_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.l.r.v).add T3_8.r.r.v).add T4_3.l.l.v).add T5_0.r.l.v) T1_1.l.l T2_4.l.r T3_8.r.r T4_3.l.l T5_0.r.l suffix567 = some suffix568 := by decide +kernel

private theorem ok_root_8_3_0_b5_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.l.r.v).add T3_8.r.r.v).add T4_3.l.l.v).add T5_0.r.r.v) T1_1.l.l T2_4.l.r T3_8.r.r T4_3.l.l T5_0.r.r suffix568 = some suffix569 := by decide +kernel

private theorem ok_root_8_3_0_b5_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.l.r.v).add T3_8.r.r.v).add T4_3.l.r.v).add T5_0.r.l.v) T1_1.l.l T2_4.l.r T3_8.r.r T4_3.l.r T5_0.r.l suffix569 = some suffix589 := by decide +kernel

private theorem ok_root_8_3_0_b5_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.l.r.v).add T3_8.r.r.v).add T4_3.l.r.v).add T5_0.r.r.v) T1_1.l.l T2_4.l.r T3_8.r.r T4_3.l.r T5_0.r.r suffix589 = some suffix608 := by decide +kernel

private theorem ok_root_8_3_0_b5_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.l.l.v).add T3_8.r.l.v).add T4_3.l.l.v).add T5_0.r.l.v) T1_1.l.r T2_4.l.l T3_8.r.l T4_3.l.l T5_0.r.l suffix608 = some suffix609 := by decide +kernel

private theorem ok_root_8_3_0_b5_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.l.l.v).add T3_8.r.l.v).add T4_3.l.l.v).add T5_0.r.r.v) T1_1.l.r T2_4.l.l T3_8.r.l T4_3.l.l T5_0.r.r suffix609 = some suffix610 := by decide +kernel

private theorem ok_root_8_3_0_b5_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.l.l.v).add T3_8.r.l.v).add T4_3.l.r.v).add T5_0.r.l.v) T1_1.l.r T2_4.l.l T3_8.r.l T4_3.l.r T5_0.r.l suffix610 = some suffix640 := by decide +kernel

private theorem ok_root_8_3_0_b5_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.l.l.v).add T3_8.r.l.v).add T4_3.l.r.v).add T5_0.r.r.v) T1_1.l.r T2_4.l.l T3_8.r.l T4_3.l.r T5_0.r.r suffix640 = some suffix662 := by decide +kernel

private theorem ok_root_8_3_0_b5_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.l.l.v).add T3_8.r.r.v).add T4_3.l.l.v).add T5_0.r.l.v) T1_1.l.r T2_4.l.l T3_8.r.r T4_3.l.l T5_0.r.l suffix662 = some suffix663 := by decide +kernel

private theorem ok_root_8_3_0_b5_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.l.l.v).add T3_8.r.r.v).add T4_3.l.l.v).add T5_0.r.r.v) T1_1.l.r T2_4.l.l T3_8.r.r T4_3.l.l T5_0.r.r suffix663 = some suffix664 := by decide +kernel

private theorem ok_root_8_3_0_b5_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.l.l.v).add T3_8.r.r.v).add T4_3.l.r.v).add T5_0.r.l.v) T1_1.l.r T2_4.l.l T3_8.r.r T4_3.l.r T5_0.r.l suffix664 = some suffix691 := by decide +kernel

private theorem ok_root_8_3_0_b5_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.l.l.v).add T3_8.r.r.v).add T4_3.l.r.v).add T5_0.r.r.v) T1_1.l.r T2_4.l.l T3_8.r.r T4_3.l.r T5_0.r.r suffix691 = some suffix714 := by decide +kernel

private theorem ok_root_8_3_0_b5_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.l.r.v).add T3_8.r.l.v).add T4_3.l.l.v).add T5_0.r.l.v) T1_1.l.r T2_4.l.r T3_8.r.l T4_3.l.l T5_0.r.l suffix714 = some suffix715 := by decide +kernel

private theorem ok_root_8_3_0_b5_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.l.r.v).add T3_8.r.l.v).add T4_3.l.l.v).add T5_0.r.r.v) T1_1.l.r T2_4.l.r T3_8.r.l T4_3.l.l T5_0.r.r suffix715 = some suffix715 := by decide +kernel

private theorem ok_root_8_3_0_b5_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.l.r.v).add T3_8.r.l.v).add T4_3.l.r.v).add T5_0.r.l.v) T1_1.l.r T2_4.l.r T3_8.r.l T4_3.l.r T5_0.r.l suffix715 = some suffix724 := by decide +kernel

private theorem ok_root_8_3_0_b5_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.l.r.v).add T3_8.r.l.v).add T4_3.l.r.v).add T5_0.r.r.v) T1_1.l.r T2_4.l.r T3_8.r.l T4_3.l.r T5_0.r.r suffix724 = some suffix729 := by decide +kernel

private theorem ok_root_8_3_0_b5_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.l.r.v).add T3_8.r.r.v).add T4_3.l.l.v).add T5_0.r.l.v) T1_1.l.r T2_4.l.r T3_8.r.r T4_3.l.l T5_0.r.l suffix729 = some suffix730 := by decide +kernel

private theorem ok_root_8_3_0_b5_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.l.r.v).add T3_8.r.r.v).add T4_3.l.l.v).add T5_0.r.r.v) T1_1.l.r T2_4.l.r T3_8.r.r T4_3.l.l T5_0.r.r suffix730 = some suffix730 := by decide +kernel

private theorem ok_root_8_3_0_b5_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.l.r.v).add T3_8.r.r.v).add T4_3.l.r.v).add T5_0.r.l.v) T1_1.l.r T2_4.l.r T3_8.r.r T4_3.l.r T5_0.r.l suffix730 = some suffix749 := by decide +kernel

private theorem ok_root_8_3_0_b5_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.l.r.v).add T3_8.r.r.v).add T4_3.l.r.v).add T5_0.r.r.v) T1_1.l.r T2_4.l.r T3_8.r.r T4_3.l.r T5_0.r.r suffix749 = some suffix763 := by decide +kernel

private theorem ok_root_8_3_0_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_4.l.v).add T3_8.r.v).add T4_3.l.v).add T5_0.r.v) T1_1.l T2_4.l T3_8.r T4_3.l T5_0.r suffix402 = some suffix763 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_1.l T2_4.l T3_8.r T4_3.l T5_0.r suffix403 = some suffix763
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix608)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix553)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix479)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix415)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix414)
            · exact ok_root_8_3_0_b5_b0
            · exact ok_root_8_3_0_b5_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix448)
            · exact ok_root_8_3_0_b5_b2
            · exact ok_root_8_3_0_b5_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix487)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix486)
            · exact ok_root_8_3_0_b5_b4
            · exact ok_root_8_3_0_b5_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix520)
            · exact ok_root_8_3_0_b5_b6
            · exact ok_root_8_3_0_b5_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix567)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix554)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix554)
            · exact ok_root_8_3_0_b5_b8
            · exact ok_root_8_3_0_b5_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix566)
            · exact ok_root_8_3_0_b5_b10
            · exact ok_root_8_3_0_b5_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix569)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix568)
            · exact ok_root_8_3_0_b5_b12
            · exact ok_root_8_3_0_b5_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix589)
            · exact ok_root_8_3_0_b5_b14
            · exact ok_root_8_3_0_b5_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix714)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix662)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix610)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix609)
            · exact ok_root_8_3_0_b5_b16
            · exact ok_root_8_3_0_b5_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix640)
            · exact ok_root_8_3_0_b5_b18
            · exact ok_root_8_3_0_b5_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix664)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix663)
            · exact ok_root_8_3_0_b5_b20
            · exact ok_root_8_3_0_b5_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix691)
            · exact ok_root_8_3_0_b5_b22
            · exact ok_root_8_3_0_b5_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix729)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix715)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix715)
            · exact ok_root_8_3_0_b5_b24
            · exact ok_root_8_3_0_b5_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix724)
            · exact ok_root_8_3_0_b5_b26
            · exact ok_root_8_3_0_b5_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix730)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix730)
            · exact ok_root_8_3_0_b5_b28
            · exact ok_root_8_3_0_b5_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix749)
            · exact ok_root_8_3_0_b5_b30
            · exact ok_root_8_3_0_b5_b31

private theorem ok_root_8_3_0_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_4.l.v).add T3_8.r.v).add T4_3.r.v).add T5_0.l.v) T1_1.l T2_4.l T3_8.r T4_3.r T5_0.l suffix763 = some suffix972 := by decide +kernel

private theorem ok_root_8_3_0_b7_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.l.l.v).add T3_8.r.l.v).add T4_3.r.l.v).add T5_0.r.l.v) T1_1.l.l T2_4.l.l T3_8.r.l T4_3.r.l T5_0.r.l suffix973 = some suffix1006 := by decide +kernel

private theorem ok_root_8_3_0_b7_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.l.l.v).add T3_8.r.l.v).add T4_3.r.l.v).add T5_0.r.r.v) T1_1.l.l T2_4.l.l T3_8.r.l T4_3.r.l T5_0.r.r suffix1006 = some suffix1039 := by decide +kernel

private theorem ok_root_8_3_0_b7_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.l.l.v).add T3_8.r.l.v).add T4_3.r.r.v).add T5_0.r.l.v) T1_1.l.l T2_4.l.l T3_8.r.l T4_3.r.r T5_0.r.l suffix1039 = some suffix1070 := by decide +kernel

private theorem ok_root_8_3_0_b7_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.l.l.v).add T3_8.r.l.v).add T4_3.r.r.v).add T5_0.r.r.v) T1_1.l.l T2_4.l.l T3_8.r.l T4_3.r.r T5_0.r.r suffix1070 = some suffix1103 := by decide +kernel

private theorem ok_root_8_3_0_b7_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.l.l.v).add T3_8.r.r.v).add T4_3.r.l.v).add T5_0.r.l.v) T1_1.l.l T2_4.l.l T3_8.r.r T4_3.r.l T5_0.r.l suffix1103 = some suffix1136 := by decide +kernel

private theorem ok_root_8_3_0_b7_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.l.l.v).add T3_8.r.r.v).add T4_3.r.l.v).add T5_0.r.r.v) T1_1.l.l T2_4.l.l T3_8.r.r T4_3.r.l T5_0.r.r suffix1136 = some suffix1169 := by decide +kernel

private theorem ok_root_8_3_0_b7_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.l.l.v).add T3_8.r.r.v).add T4_3.r.r.v).add T5_0.r.l.v) T1_1.l.l T2_4.l.l T3_8.r.r T4_3.r.r T5_0.r.l suffix1169 = some suffix1202 := by decide +kernel

private theorem ok_root_8_3_0_b7_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.l.l.v).add T3_8.r.r.v).add T4_3.r.r.v).add T5_0.r.r.v) T1_1.l.l T2_4.l.l T3_8.r.r T4_3.r.r T5_0.r.r suffix1202 = some suffix1235 := by decide +kernel

private theorem ok_root_8_3_0_b7_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.l.r.v).add T3_8.r.l.v).add T4_3.r.l.v).add T5_0.r.l.v) T1_1.l.l T2_4.l.r T3_8.r.l T4_3.r.l T5_0.r.l suffix1235 = some suffix1258 := by decide +kernel

private theorem ok_root_8_3_0_b7_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.l.r.v).add T3_8.r.l.v).add T4_3.r.l.v).add T5_0.r.r.v) T1_1.l.l T2_4.l.r T3_8.r.l T4_3.r.l T5_0.r.r suffix1258 = some suffix1259 := by decide +kernel

private theorem ok_root_8_3_0_b7_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.l.r.v).add T3_8.r.l.v).add T4_3.r.r.v).add T5_0.r.l.v) T1_1.l.l T2_4.l.r T3_8.r.l T4_3.r.r T5_0.r.l suffix1259 = some suffix1260 := by decide +kernel

private theorem ok_root_8_3_0_b7_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.l.r.v).add T3_8.r.l.v).add T4_3.r.r.v).add T5_0.r.r.v) T1_1.l.l T2_4.l.r T3_8.r.l T4_3.r.r T5_0.r.r suffix1260 = some suffix1261 := by decide +kernel

private theorem ok_root_8_3_0_b7_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.l.r.v).add T3_8.r.r.v).add T4_3.r.l.v).add T5_0.r.l.v) T1_1.l.l T2_4.l.r T3_8.r.r T4_3.r.l T5_0.r.l suffix1261 = some suffix1294 := by decide +kernel

private theorem ok_root_8_3_0_b7_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.l.r.v).add T3_8.r.r.v).add T4_3.r.l.v).add T5_0.r.r.v) T1_1.l.l T2_4.l.r T3_8.r.r T4_3.r.l T5_0.r.r suffix1294 = some suffix1327 := by decide +kernel

private theorem ok_root_8_3_0_b7_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.l.r.v).add T3_8.r.r.v).add T4_3.r.r.v).add T5_0.r.l.v) T1_1.l.l T2_4.l.r T3_8.r.r T4_3.r.r T5_0.r.l suffix1327 = some suffix1360 := by decide +kernel

private theorem ok_root_8_3_0_b7_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.l.r.v).add T3_8.r.r.v).add T4_3.r.r.v).add T5_0.r.r.v) T1_1.l.l T2_4.l.r T3_8.r.r T4_3.r.r T5_0.r.r suffix1360 = some suffix1393 := by decide +kernel

private theorem ok_root_8_3_0_b7_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.l.l.v).add T3_8.r.l.v).add T4_3.r.l.v).add T5_0.r.l.v) T1_1.l.r T2_4.l.l T3_8.r.l T4_3.r.l T5_0.r.l suffix1393 = some suffix1424 := by decide +kernel

private theorem ok_root_8_3_0_b7_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.l.l.v).add T3_8.r.l.v).add T4_3.r.l.v).add T5_0.r.r.v) T1_1.l.r T2_4.l.l T3_8.r.l T4_3.r.l T5_0.r.r suffix1424 = some suffix1457 := by decide +kernel

private theorem ok_root_8_3_0_b7_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.l.l.v).add T3_8.r.l.v).add T4_3.r.r.v).add T5_0.r.l.v) T1_1.l.r T2_4.l.l T3_8.r.l T4_3.r.r T5_0.r.l suffix1457 = some suffix1478 := by decide +kernel

private theorem ok_root_8_3_0_b7_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.l.l.v).add T3_8.r.l.v).add T4_3.r.r.v).add T5_0.r.r.v) T1_1.l.r T2_4.l.l T3_8.r.l T4_3.r.r T5_0.r.r suffix1478 = some suffix1511 := by decide +kernel

private theorem ok_root_8_3_0_b7_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.l.l.v).add T3_8.r.r.v).add T4_3.r.l.v).add T5_0.r.l.v) T1_1.l.r T2_4.l.l T3_8.r.r T4_3.r.l T5_0.r.l suffix1511 = some suffix1544 := by decide +kernel

private theorem ok_root_8_3_0_b7_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.l.l.v).add T3_8.r.r.v).add T4_3.r.l.v).add T5_0.r.r.v) T1_1.l.r T2_4.l.l T3_8.r.r T4_3.r.l T5_0.r.r suffix1544 = some suffix1577 := by decide +kernel

private theorem ok_root_8_3_0_b7_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.l.l.v).add T3_8.r.r.v).add T4_3.r.r.v).add T5_0.r.l.v) T1_1.l.r T2_4.l.l T3_8.r.r T4_3.r.r T5_0.r.l suffix1577 = some suffix1610 := by decide +kernel

private theorem ok_root_8_3_0_b7_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.l.l.v).add T3_8.r.r.v).add T4_3.r.r.v).add T5_0.r.r.v) T1_1.l.r T2_4.l.l T3_8.r.r T4_3.r.r T5_0.r.r suffix1610 = some suffix1643 := by decide +kernel

private theorem ok_root_8_3_0_b7_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.l.r.v).add T3_8.r.l.v).add T4_3.r.l.v).add T5_0.r.l.v) T1_1.l.r T2_4.l.r T3_8.r.l T4_3.r.l T5_0.r.l suffix1643 = some suffix1664 := by decide +kernel

private theorem ok_root_8_3_0_b7_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.l.r.v).add T3_8.r.l.v).add T4_3.r.l.v).add T5_0.r.r.v) T1_1.l.r T2_4.l.r T3_8.r.l T4_3.r.l T5_0.r.r suffix1664 = some suffix1687 := by decide +kernel

private theorem ok_root_8_3_0_b7_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.l.r.v).add T3_8.r.l.v).add T4_3.r.r.v).add T5_0.r.l.v) T1_1.l.r T2_4.l.r T3_8.r.l T4_3.r.r T5_0.r.l suffix1687 = some suffix1688 := by decide +kernel

private theorem ok_root_8_3_0_b7_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.l.r.v).add T3_8.r.l.v).add T4_3.r.r.v).add T5_0.r.r.v) T1_1.l.r T2_4.l.r T3_8.r.l T4_3.r.r T5_0.r.r suffix1688 = some suffix1689 := by decide +kernel

private theorem ok_root_8_3_0_b7_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.l.r.v).add T3_8.r.r.v).add T4_3.r.l.v).add T5_0.r.l.v) T1_1.l.r T2_4.l.r T3_8.r.r T4_3.r.l T5_0.r.l suffix1689 = some suffix1722 := by decide +kernel

private theorem ok_root_8_3_0_b7_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.l.r.v).add T3_8.r.r.v).add T4_3.r.l.v).add T5_0.r.r.v) T1_1.l.r T2_4.l.r T3_8.r.r T4_3.r.l T5_0.r.r suffix1722 = some suffix1755 := by decide +kernel

private theorem ok_root_8_3_0_b7_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.l.r.v).add T3_8.r.r.v).add T4_3.r.r.v).add T5_0.r.l.v) T1_1.l.r T2_4.l.r T3_8.r.r T4_3.r.r T5_0.r.l suffix1755 = some suffix1787 := by decide +kernel

private theorem ok_root_8_3_0_b7_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.l.r.v).add T3_8.r.r.v).add T4_3.r.r.v).add T5_0.r.r.v) T1_1.l.r T2_4.l.r T3_8.r.r T4_3.r.r T5_0.r.r suffix1787 = some suffix1820 := by decide +kernel

private theorem ok_root_8_3_0_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_4.l.v).add T3_8.r.v).add T4_3.r.v).add T5_0.r.v) T1_1.l T2_4.l T3_8.r T4_3.r T5_0.r suffix972 = some suffix1820 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_1.l T2_4.l T3_8.r T4_3.r T5_0.r suffix973 = some suffix1820
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1393)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1235)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1103)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1039)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1006)
            · exact ok_root_8_3_0_b7_b0
            · exact ok_root_8_3_0_b7_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1070)
            · exact ok_root_8_3_0_b7_b2
            · exact ok_root_8_3_0_b7_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1169)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1136)
            · exact ok_root_8_3_0_b7_b4
            · exact ok_root_8_3_0_b7_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1202)
            · exact ok_root_8_3_0_b7_b6
            · exact ok_root_8_3_0_b7_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1261)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1259)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1258)
            · exact ok_root_8_3_0_b7_b8
            · exact ok_root_8_3_0_b7_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1260)
            · exact ok_root_8_3_0_b7_b10
            · exact ok_root_8_3_0_b7_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1327)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1294)
            · exact ok_root_8_3_0_b7_b12
            · exact ok_root_8_3_0_b7_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1360)
            · exact ok_root_8_3_0_b7_b14
            · exact ok_root_8_3_0_b7_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1643)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1511)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1457)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1424)
            · exact ok_root_8_3_0_b7_b16
            · exact ok_root_8_3_0_b7_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1478)
            · exact ok_root_8_3_0_b7_b18
            · exact ok_root_8_3_0_b7_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1577)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1544)
            · exact ok_root_8_3_0_b7_b20
            · exact ok_root_8_3_0_b7_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1610)
            · exact ok_root_8_3_0_b7_b22
            · exact ok_root_8_3_0_b7_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1689)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1687)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1664)
            · exact ok_root_8_3_0_b7_b24
            · exact ok_root_8_3_0_b7_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1688)
            · exact ok_root_8_3_0_b7_b26
            · exact ok_root_8_3_0_b7_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1755)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1722)
            · exact ok_root_8_3_0_b7_b28
            · exact ok_root_8_3_0_b7_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1787)
            · exact ok_root_8_3_0_b7_b30
            · exact ok_root_8_3_0_b7_b31

private theorem ok_root_8_3_0_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_4.r.v).add T3_8.l.v).add T4_3.l.v).add T5_0.l.v) T1_1.l T2_4.r T3_8.l T4_3.l T5_0.l suffix1820 = some suffix1821 := by decide +kernel

private theorem ok_root_8_3_0_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_4.r.v).add T3_8.l.v).add T4_3.l.v).add T5_0.r.v) T1_1.l T2_4.r T3_8.l T4_3.l T5_0.r suffix1821 = some suffix1822 := by decide +kernel

private theorem ok_root_8_3_0_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_4.r.v).add T3_8.l.v).add T4_3.r.v).add T5_0.l.v) T1_1.l T2_4.r T3_8.l T4_3.r T5_0.l suffix1822 = some suffix1822 := by decide +kernel

private theorem ok_root_8_3_0_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_4.r.v).add T3_8.l.v).add T4_3.r.v).add T5_0.r.v) T1_1.l T2_4.r T3_8.l T4_3.r T5_0.r suffix1822 = some suffix1823 := by decide +kernel

private theorem ok_root_8_3_0_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_4.r.v).add T3_8.r.v).add T4_3.l.v).add T5_0.l.v) T1_1.l T2_4.r T3_8.r T4_3.l T5_0.l suffix1823 = some suffix1826 := by decide +kernel

private theorem ok_root_8_3_0_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_4.r.v).add T3_8.r.v).add T4_3.l.v).add T5_0.r.v) T1_1.l T2_4.r T3_8.r T4_3.l T5_0.r suffix1826 = some suffix1832 := by decide +kernel

private theorem ok_root_8_3_0_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_4.r.v).add T3_8.r.v).add T4_3.r.v).add T5_0.l.v) T1_1.l T2_4.r T3_8.r T4_3.r T5_0.l suffix1832 = some suffix1837 := by decide +kernel

private theorem ok_root_8_3_0_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_4.r.v).add T3_8.r.v).add T4_3.r.v).add T5_0.r.v) T1_1.l T2_4.r T3_8.r T4_3.r T5_0.r suffix1837 = some suffix1864 := by decide +kernel

private theorem ok_root_8_3_0_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_4.l.v).add T3_8.l.v).add T4_3.l.v).add T5_0.l.v) T1_1.r T2_4.l T3_8.l T4_3.l T5_0.l suffix1864 = some suffix1865 := by decide +kernel

private theorem ok_root_8_3_0_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_4.l.v).add T3_8.l.v).add T4_3.l.v).add T5_0.r.v) T1_1.r T2_4.l T3_8.l T4_3.l T5_0.r suffix1865 = some suffix1868 := by decide +kernel

private theorem ok_root_8_3_0_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_4.l.v).add T3_8.l.v).add T4_3.r.v).add T5_0.l.v) T1_1.r T2_4.l T3_8.l T4_3.r T5_0.l suffix1868 = some suffix1869 := by decide +kernel

private theorem ok_root_8_3_0_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_4.l.v).add T3_8.l.v).add T4_3.r.v).add T5_0.r.v) T1_1.r T2_4.l T3_8.l T4_3.r T5_0.r suffix1869 = some suffix1873 := by decide +kernel

private theorem ok_root_8_3_0_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_4.l.v).add T3_8.r.v).add T4_3.l.v).add T5_0.l.v) T1_1.r T2_4.l T3_8.r T4_3.l T5_0.l suffix1873 = some suffix1878 := by decide +kernel

private theorem ok_root_8_3_0_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_4.l.v).add T3_8.r.v).add T4_3.l.v).add T5_0.r.v) T1_1.r T2_4.l T3_8.r T4_3.l T5_0.r suffix1878 = some suffix1887 := by decide +kernel

private theorem ok_root_8_3_0_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_4.l.v).add T3_8.r.v).add T4_3.r.v).add T5_0.l.v) T1_1.r T2_4.l T3_8.r T4_3.r T5_0.l suffix1887 = some suffix1894 := by decide +kernel

private theorem ok_root_8_3_0_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_4.l.v).add T3_8.r.v).add T4_3.r.v).add T5_0.r.v) T1_1.r T2_4.l T3_8.r T4_3.r T5_0.r suffix1894 = some suffix1929 := by decide +kernel

private theorem ok_root_8_3_0_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_4.r.v).add T3_8.l.v).add T4_3.l.v).add T5_0.l.v) T1_1.r T2_4.r T3_8.l T4_3.l T5_0.l suffix1929 = some suffix1930 := by decide +kernel

private theorem ok_root_8_3_0_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_4.r.v).add T3_8.l.v).add T4_3.l.v).add T5_0.r.v) T1_1.r T2_4.r T3_8.l T4_3.l T5_0.r suffix1930 = some suffix1931 := by decide +kernel

private theorem ok_root_8_3_0_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_4.r.v).add T3_8.l.v).add T4_3.r.v).add T5_0.l.v) T1_1.r T2_4.r T3_8.l T4_3.r T5_0.l suffix1931 = some suffix1931 := by decide +kernel

private theorem ok_root_8_3_0_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_4.r.v).add T3_8.l.v).add T4_3.r.v).add T5_0.r.v) T1_1.r T2_4.r T3_8.l T4_3.r T5_0.r suffix1931 = some suffix1932 := by decide +kernel

private theorem ok_root_8_3_0_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_4.r.v).add T3_8.r.v).add T4_3.l.v).add T5_0.l.v) T1_1.r T2_4.r T3_8.r T4_3.l T5_0.l suffix1932 = some suffix1933 := by decide +kernel

private theorem ok_root_8_3_0_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_4.r.v).add T3_8.r.v).add T4_3.l.v).add T5_0.r.v) T1_1.r T2_4.r T3_8.r T4_3.l T5_0.r suffix1933 = some suffix1936 := by decide +kernel

private theorem ok_root_8_3_0_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_4.r.v).add T3_8.r.v).add T4_3.r.v).add T5_0.l.v) T1_1.r T2_4.r T3_8.r T4_3.r T5_0.l suffix1936 = some suffix1938 := by decide +kernel

private theorem ok_root_8_3_0_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_4.r.v).add T3_8.r.v).add T4_3.r.v).add T5_0.r.v) T1_1.r T2_4.r T3_8.r T4_3.r T5_0.r suffix1938 = some suffix1949 := by decide +kernel

private theorem ok_root_8_3_0 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_1.v).add T2_4.v).add T3_8.v).add T4_3.v).add T5_0.v) T1_1 T2_4 T3_8 T4_3 T5_0 suffix123 = some suffix1949 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_1 T2_4 T3_8 T4_3 T5_0 suffix124 = some suffix1949
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1864)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1820)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix284)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix210)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix145)
            · exact ok_root_8_3_0_b0
            · exact ok_root_8_3_0_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix215)
            · exact ok_root_8_3_0_b2
            · exact ok_root_8_3_0_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix763)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix402)
            · exact ok_root_8_3_0_b4
            · exact ok_root_8_3_0_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix972)
            · exact ok_root_8_3_0_b6
            · exact ok_root_8_3_0_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1823)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1822)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1821)
            · exact ok_root_8_3_0_b8
            · exact ok_root_8_3_0_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1822)
            · exact ok_root_8_3_0_b10
            · exact ok_root_8_3_0_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1832)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1826)
            · exact ok_root_8_3_0_b12
            · exact ok_root_8_3_0_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1837)
            · exact ok_root_8_3_0_b14
            · exact ok_root_8_3_0_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1929)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1873)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1868)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1865)
            · exact ok_root_8_3_0_b16
            · exact ok_root_8_3_0_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1869)
            · exact ok_root_8_3_0_b18
            · exact ok_root_8_3_0_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1887)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1878)
            · exact ok_root_8_3_0_b20
            · exact ok_root_8_3_0_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1894)
            · exact ok_root_8_3_0_b22
            · exact ok_root_8_3_0_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1932)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1931)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1930)
            · exact ok_root_8_3_0_b24
            · exact ok_root_8_3_0_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1931)
            · exact ok_root_8_3_0_b26
            · exact ok_root_8_3_0_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1936)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1933)
            · exact ok_root_8_3_0_b28
            · exact ok_root_8_3_0_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1938)
            · exact ok_root_8_3_0_b30
            · exact ok_root_8_3_0_b31

private theorem ok_root_8_3_1_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_4.l.v).add T3_8.l.v).add T4_3.l.v).add T5_1.l.v) T1_1.l T2_4.l T3_8.l T4_3.l T5_1.l suffix1950 = some suffix1953 := by decide +kernel

private theorem ok_root_8_3_1_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_4.l.v).add T3_8.l.v).add T4_3.l.v).add T5_1.r.v) T1_1.l T2_4.l T3_8.l T4_3.l T5_1.r suffix1953 = some suffix1953 := by decide +kernel

private theorem ok_root_8_3_1_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_4.l.v).add T3_8.l.v).add T4_3.r.v).add T5_1.l.v) T1_1.l T2_4.l T3_8.l T4_3.r T5_1.l suffix1953 = some suffix1964 := by decide +kernel

private theorem ok_root_8_3_1_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_4.l.v).add T3_8.l.v).add T4_3.r.v).add T5_1.r.v) T1_1.l T2_4.l T3_8.l T4_3.r T5_1.r suffix1964 = some suffix1965 := by decide +kernel

private theorem ok_root_8_3_1_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_4.l.v).add T3_8.r.v).add T4_3.l.v).add T5_1.l.v) T1_1.l T2_4.l T3_8.r T4_3.l T5_1.l suffix1965 = some suffix1975 := by decide +kernel

private theorem ok_root_8_3_1_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_4.l.v).add T3_8.r.v).add T4_3.l.v).add T5_1.r.v) T1_1.l T2_4.l T3_8.r T4_3.l T5_1.r suffix1975 = some suffix1975 := by decide +kernel

private theorem ok_root_8_3_1_b6_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.l.l.v).add T3_8.r.l.v).add T4_3.r.l.v).add T5_1.l.l.v) T1_1.l.l T2_4.l.l T3_8.r.l T4_3.r.l T5_1.l.l suffix1976 = some suffix2008 := by decide +kernel

private theorem ok_root_8_3_1_b6_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.l.l.v).add T3_8.r.l.v).add T4_3.r.l.v).add T5_1.l.r.v) T1_1.l.l T2_4.l.l T3_8.r.l T4_3.r.l T5_1.l.r suffix2008 = some suffix2009 := by decide +kernel

private theorem ok_root_8_3_1_b6_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.l.l.v).add T3_8.r.l.v).add T4_3.r.r.v).add T5_1.l.l.v) T1_1.l.l T2_4.l.l T3_8.r.l T4_3.r.r T5_1.l.l suffix2009 = some suffix2042 := by decide +kernel

private theorem ok_root_8_3_1_b6_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.l.l.v).add T3_8.r.l.v).add T4_3.r.r.v).add T5_1.l.r.v) T1_1.l.l T2_4.l.l T3_8.r.l T4_3.r.r T5_1.l.r suffix2042 = some suffix2043 := by decide +kernel

private theorem ok_root_8_3_1_b6_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.l.l.v).add T3_8.r.r.v).add T4_3.r.l.v).add T5_1.l.l.v) T1_1.l.l T2_4.l.l T3_8.r.r T4_3.r.l T5_1.l.l suffix2043 = some suffix2076 := by decide +kernel

private theorem ok_root_8_3_1_b6_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.l.l.v).add T3_8.r.r.v).add T4_3.r.l.v).add T5_1.l.r.v) T1_1.l.l T2_4.l.l T3_8.r.r T4_3.r.l T5_1.l.r suffix2076 = some suffix2077 := by decide +kernel

private theorem ok_root_8_3_1_b6_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.l.l.v).add T3_8.r.r.v).add T4_3.r.r.v).add T5_1.l.l.v) T1_1.l.l T2_4.l.l T3_8.r.r T4_3.r.r T5_1.l.l suffix2077 = some suffix2110 := by decide +kernel

private theorem ok_root_8_3_1_b6_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.l.l.v).add T3_8.r.r.v).add T4_3.r.r.v).add T5_1.l.r.v) T1_1.l.l T2_4.l.l T3_8.r.r T4_3.r.r T5_1.l.r suffix2110 = some suffix2111 := by decide +kernel

private theorem ok_root_8_3_1_b6_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.l.r.v).add T3_8.r.l.v).add T4_3.r.l.v).add T5_1.l.l.v) T1_1.l.l T2_4.l.r T3_8.r.l T4_3.r.l T5_1.l.l suffix2111 = some suffix2112 := by decide +kernel

private theorem ok_root_8_3_1_b6_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.l.r.v).add T3_8.r.l.v).add T4_3.r.l.v).add T5_1.l.r.v) T1_1.l.l T2_4.l.r T3_8.r.l T4_3.r.l T5_1.l.r suffix2112 = some suffix2113 := by decide +kernel

private theorem ok_root_8_3_1_b6_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.l.r.v).add T3_8.r.l.v).add T4_3.r.r.v).add T5_1.l.l.v) T1_1.l.l T2_4.l.r T3_8.r.l T4_3.r.r T5_1.l.l suffix2113 = some suffix2114 := by decide +kernel

private theorem ok_root_8_3_1_b6_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.l.r.v).add T3_8.r.l.v).add T4_3.r.r.v).add T5_1.l.r.v) T1_1.l.l T2_4.l.r T3_8.r.l T4_3.r.r T5_1.l.r suffix2114 = some suffix2115 := by decide +kernel

private theorem ok_root_8_3_1_b6_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.l.r.v).add T3_8.r.r.v).add T4_3.r.l.v).add T5_1.l.l.v) T1_1.l.l T2_4.l.r T3_8.r.r T4_3.r.l T5_1.l.l suffix2115 = some suffix2144 := by decide +kernel

private theorem ok_root_8_3_1_b6_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.l.r.v).add T3_8.r.r.v).add T4_3.r.l.v).add T5_1.l.r.v) T1_1.l.l T2_4.l.r T3_8.r.r T4_3.r.l T5_1.l.r suffix2144 = some suffix2145 := by decide +kernel

private theorem ok_root_8_3_1_b6_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.l.r.v).add T3_8.r.r.v).add T4_3.r.r.v).add T5_1.l.l.v) T1_1.l.l T2_4.l.r T3_8.r.r T4_3.r.r T5_1.l.l suffix2145 = some suffix2178 := by decide +kernel

private theorem ok_root_8_3_1_b6_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.l.r.v).add T3_8.r.r.v).add T4_3.r.r.v).add T5_1.l.r.v) T1_1.l.l T2_4.l.r T3_8.r.r T4_3.r.r T5_1.l.r suffix2178 = some suffix2179 := by decide +kernel

private theorem ok_root_8_3_1_b6_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.l.l.v).add T3_8.r.l.v).add T4_3.r.l.v).add T5_1.l.l.v) T1_1.l.r T2_4.l.l T3_8.r.l T4_3.r.l T5_1.l.l suffix2179 = some suffix2180 := by decide +kernel

private theorem ok_root_8_3_1_b6_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.l.l.v).add T3_8.r.l.v).add T4_3.r.l.v).add T5_1.l.r.v) T1_1.l.r T2_4.l.l T3_8.r.l T4_3.r.l T5_1.l.r suffix2180 = some suffix2181 := by decide +kernel

private theorem ok_root_8_3_1_b6_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.l.l.v).add T3_8.r.l.v).add T4_3.r.r.v).add T5_1.l.l.v) T1_1.l.r T2_4.l.l T3_8.r.l T4_3.r.r T5_1.l.l suffix2181 = some suffix2182 := by decide +kernel

private theorem ok_root_8_3_1_b6_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.l.l.v).add T3_8.r.l.v).add T4_3.r.r.v).add T5_1.l.r.v) T1_1.l.r T2_4.l.l T3_8.r.l T4_3.r.r T5_1.l.r suffix2182 = some suffix2183 := by decide +kernel

private theorem ok_root_8_3_1_b6_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.l.l.v).add T3_8.r.r.v).add T4_3.r.l.v).add T5_1.l.l.v) T1_1.l.r T2_4.l.l T3_8.r.r T4_3.r.l T5_1.l.l suffix2183 = some suffix2215 := by decide +kernel

private theorem ok_root_8_3_1_b6_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.l.l.v).add T3_8.r.r.v).add T4_3.r.l.v).add T5_1.l.r.v) T1_1.l.r T2_4.l.l T3_8.r.r T4_3.r.l T5_1.l.r suffix2215 = some suffix2216 := by decide +kernel

private theorem ok_root_8_3_1_b6_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.l.l.v).add T3_8.r.r.v).add T4_3.r.r.v).add T5_1.l.l.v) T1_1.l.r T2_4.l.l T3_8.r.r T4_3.r.r T5_1.l.l suffix2216 = some suffix2249 := by decide +kernel

private theorem ok_root_8_3_1_b6_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.l.l.v).add T3_8.r.r.v).add T4_3.r.r.v).add T5_1.l.r.v) T1_1.l.r T2_4.l.l T3_8.r.r T4_3.r.r T5_1.l.r suffix2249 = some suffix2250 := by decide +kernel

private theorem ok_root_8_3_1_b6_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.l.r.v).add T3_8.r.l.v).add T4_3.r.l.v).add T5_1.l.l.v) T1_1.l.r T2_4.l.r T3_8.r.l T4_3.r.l T5_1.l.l suffix2250 = some suffix2251 := by decide +kernel

private theorem ok_root_8_3_1_b6_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.l.r.v).add T3_8.r.l.v).add T4_3.r.l.v).add T5_1.l.r.v) T1_1.l.r T2_4.l.r T3_8.r.l T4_3.r.l T5_1.l.r suffix2251 = some suffix2252 := by decide +kernel

private theorem ok_root_8_3_1_b6_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.l.r.v).add T3_8.r.l.v).add T4_3.r.r.v).add T5_1.l.l.v) T1_1.l.r T2_4.l.r T3_8.r.l T4_3.r.r T5_1.l.l suffix2252 = some suffix2253 := by decide +kernel

private theorem ok_root_8_3_1_b6_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.l.r.v).add T3_8.r.l.v).add T4_3.r.r.v).add T5_1.l.r.v) T1_1.l.r T2_4.l.r T3_8.r.l T4_3.r.r T5_1.l.r suffix2253 = some suffix2254 := by decide +kernel

private theorem ok_root_8_3_1_b6_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.l.r.v).add T3_8.r.r.v).add T4_3.r.l.v).add T5_1.l.l.v) T1_1.l.r T2_4.l.r T3_8.r.r T4_3.r.l T5_1.l.l suffix2254 = some suffix2279 := by decide +kernel

private theorem ok_root_8_3_1_b6_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.l.r.v).add T3_8.r.r.v).add T4_3.r.l.v).add T5_1.l.r.v) T1_1.l.r T2_4.l.r T3_8.r.r T4_3.r.l T5_1.l.r suffix2279 = some suffix2280 := by decide +kernel

private theorem ok_root_8_3_1_b6_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.l.r.v).add T3_8.r.r.v).add T4_3.r.r.v).add T5_1.l.l.v) T1_1.l.r T2_4.l.r T3_8.r.r T4_3.r.r T5_1.l.l suffix2280 = some suffix2313 := by decide +kernel

private theorem ok_root_8_3_1_b6_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.l.r.v).add T3_8.r.r.v).add T4_3.r.r.v).add T5_1.l.r.v) T1_1.l.r T2_4.l.r T3_8.r.r T4_3.r.r T5_1.l.r suffix2313 = some suffix2314 := by decide +kernel

private theorem ok_root_8_3_1_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_4.l.v).add T3_8.r.v).add T4_3.r.v).add T5_1.l.v) T1_1.l T2_4.l T3_8.r T4_3.r T5_1.l suffix1975 = some suffix2314 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_1.l T2_4.l T3_8.r T4_3.r T5_1.l suffix1976 = some suffix2314
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2179)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2111)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2043)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2009)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2008)
            · exact ok_root_8_3_1_b6_b0
            · exact ok_root_8_3_1_b6_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2042)
            · exact ok_root_8_3_1_b6_b2
            · exact ok_root_8_3_1_b6_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2077)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2076)
            · exact ok_root_8_3_1_b6_b4
            · exact ok_root_8_3_1_b6_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2110)
            · exact ok_root_8_3_1_b6_b6
            · exact ok_root_8_3_1_b6_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2115)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2113)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2112)
            · exact ok_root_8_3_1_b6_b8
            · exact ok_root_8_3_1_b6_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2114)
            · exact ok_root_8_3_1_b6_b10
            · exact ok_root_8_3_1_b6_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2145)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2144)
            · exact ok_root_8_3_1_b6_b12
            · exact ok_root_8_3_1_b6_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2178)
            · exact ok_root_8_3_1_b6_b14
            · exact ok_root_8_3_1_b6_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2250)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2183)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2181)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2180)
            · exact ok_root_8_3_1_b6_b16
            · exact ok_root_8_3_1_b6_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2182)
            · exact ok_root_8_3_1_b6_b18
            · exact ok_root_8_3_1_b6_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2216)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2215)
            · exact ok_root_8_3_1_b6_b20
            · exact ok_root_8_3_1_b6_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2249)
            · exact ok_root_8_3_1_b6_b22
            · exact ok_root_8_3_1_b6_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2254)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2252)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2251)
            · exact ok_root_8_3_1_b6_b24
            · exact ok_root_8_3_1_b6_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2253)
            · exact ok_root_8_3_1_b6_b26
            · exact ok_root_8_3_1_b6_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2280)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2279)
            · exact ok_root_8_3_1_b6_b28
            · exact ok_root_8_3_1_b6_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2313)
            · exact ok_root_8_3_1_b6_b30
            · exact ok_root_8_3_1_b6_b31

private theorem ok_root_8_3_1_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_4.l.v).add T3_8.r.v).add T4_3.r.v).add T5_1.r.v) T1_1.l T2_4.l T3_8.r T4_3.r T5_1.r suffix2314 = some suffix2315 := by decide +kernel

private theorem ok_root_8_3_1_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_4.r.v).add T3_8.l.v).add T4_3.l.v).add T5_1.l.v) T1_1.l T2_4.r T3_8.l T4_3.l T5_1.l suffix2315 = some suffix2315 := by decide +kernel

private theorem ok_root_8_3_1_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_4.r.v).add T3_8.l.v).add T4_3.l.v).add T5_1.r.v) T1_1.l T2_4.r T3_8.l T4_3.l T5_1.r suffix2315 = some suffix2315 := by decide +kernel

private theorem ok_root_8_3_1_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_4.r.v).add T3_8.l.v).add T4_3.r.v).add T5_1.l.v) T1_1.l T2_4.r T3_8.l T4_3.r T5_1.l suffix2315 = some suffix2316 := by decide +kernel

private theorem ok_root_8_3_1_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_4.r.v).add T3_8.l.v).add T4_3.r.v).add T5_1.r.v) T1_1.l T2_4.r T3_8.l T4_3.r T5_1.r suffix2316 = some suffix2316 := by decide +kernel

private theorem ok_root_8_3_1_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_4.r.v).add T3_8.r.v).add T4_3.l.v).add T5_1.l.v) T1_1.l T2_4.r T3_8.r T4_3.l T5_1.l suffix2316 = some suffix2317 := by decide +kernel

private theorem ok_root_8_3_1_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_4.r.v).add T3_8.r.v).add T4_3.l.v).add T5_1.r.v) T1_1.l T2_4.r T3_8.r T4_3.l T5_1.r suffix2317 = some suffix2317 := by decide +kernel

private theorem ok_root_8_3_1_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_4.r.v).add T3_8.r.v).add T4_3.r.v).add T5_1.l.v) T1_1.l T2_4.r T3_8.r T4_3.r T5_1.l suffix2317 = some suffix2327 := by decide +kernel

private theorem ok_root_8_3_1_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_4.r.v).add T3_8.r.v).add T4_3.r.v).add T5_1.r.v) T1_1.l T2_4.r T3_8.r T4_3.r T5_1.r suffix2327 = some suffix2327 := by decide +kernel

private theorem ok_root_8_3_1_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_4.l.v).add T3_8.l.v).add T4_3.l.v).add T5_1.l.v) T1_1.r T2_4.l T3_8.l T4_3.l T5_1.l suffix2327 = some suffix2328 := by decide +kernel

private theorem ok_root_8_3_1_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_4.l.v).add T3_8.l.v).add T4_3.l.v).add T5_1.r.v) T1_1.r T2_4.l T3_8.l T4_3.l T5_1.r suffix2328 = some suffix2328 := by decide +kernel

private theorem ok_root_8_3_1_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_4.l.v).add T3_8.l.v).add T4_3.r.v).add T5_1.l.v) T1_1.r T2_4.l T3_8.l T4_3.r T5_1.l suffix2328 = some suffix2329 := by decide +kernel

private theorem ok_root_8_3_1_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_4.l.v).add T3_8.l.v).add T4_3.r.v).add T5_1.r.v) T1_1.r T2_4.l T3_8.l T4_3.r T5_1.r suffix2329 = some suffix2329 := by decide +kernel

private theorem ok_root_8_3_1_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_4.l.v).add T3_8.r.v).add T4_3.l.v).add T5_1.l.v) T1_1.r T2_4.l T3_8.r T4_3.l T5_1.l suffix2329 = some suffix2330 := by decide +kernel

private theorem ok_root_8_3_1_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_4.l.v).add T3_8.r.v).add T4_3.l.v).add T5_1.r.v) T1_1.r T2_4.l T3_8.r T4_3.l T5_1.r suffix2330 = some suffix2330 := by decide +kernel

private theorem ok_root_8_3_1_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_4.l.v).add T3_8.r.v).add T4_3.r.v).add T5_1.l.v) T1_1.r T2_4.l T3_8.r T4_3.r T5_1.l suffix2330 = some suffix2345 := by decide +kernel

private theorem ok_root_8_3_1_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_4.l.v).add T3_8.r.v).add T4_3.r.v).add T5_1.r.v) T1_1.r T2_4.l T3_8.r T4_3.r T5_1.r suffix2345 = some suffix2346 := by decide +kernel

private theorem ok_root_8_3_1_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_4.r.v).add T3_8.l.v).add T4_3.l.v).add T5_1.l.v) T1_1.r T2_4.r T3_8.l T4_3.l T5_1.l suffix2346 = some suffix2346 := by decide +kernel

private theorem ok_root_8_3_1_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_4.r.v).add T3_8.l.v).add T4_3.l.v).add T5_1.r.v) T1_1.r T2_4.r T3_8.l T4_3.l T5_1.r suffix2346 = some suffix2346 := by decide +kernel

private theorem ok_root_8_3_1_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_4.r.v).add T3_8.l.v).add T4_3.r.v).add T5_1.l.v) T1_1.r T2_4.r T3_8.l T4_3.r T5_1.l suffix2346 = some suffix2346 := by decide +kernel

private theorem ok_root_8_3_1_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_4.r.v).add T3_8.l.v).add T4_3.r.v).add T5_1.r.v) T1_1.r T2_4.r T3_8.l T4_3.r T5_1.r suffix2346 = some suffix2346 := by decide +kernel

private theorem ok_root_8_3_1_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_4.r.v).add T3_8.r.v).add T4_3.l.v).add T5_1.l.v) T1_1.r T2_4.r T3_8.r T4_3.l T5_1.l suffix2346 = some suffix2347 := by decide +kernel

private theorem ok_root_8_3_1_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_4.r.v).add T3_8.r.v).add T4_3.l.v).add T5_1.r.v) T1_1.r T2_4.r T3_8.r T4_3.l T5_1.r suffix2347 = some suffix2347 := by decide +kernel

private theorem ok_root_8_3_1_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_4.r.v).add T3_8.r.v).add T4_3.r.v).add T5_1.l.v) T1_1.r T2_4.r T3_8.r T4_3.r T5_1.l suffix2347 = some suffix2348 := by decide +kernel

private theorem ok_root_8_3_1_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_4.r.v).add T3_8.r.v).add T4_3.r.v).add T5_1.r.v) T1_1.r T2_4.r T3_8.r T4_3.r T5_1.r suffix2348 = some suffix2348 := by decide +kernel

private theorem ok_root_8_3_1 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_1.v).add T2_4.v).add T3_8.v).add T4_3.v).add T5_1.v) T1_1 T2_4 T3_8 T4_3 T5_1 suffix1949 = some suffix2348 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_1 T2_4 T3_8 T4_3 T5_1 suffix1950 = some suffix2348
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2327)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2315)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1965)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1953)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1953)
            · exact ok_root_8_3_1_b0
            · exact ok_root_8_3_1_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1964)
            · exact ok_root_8_3_1_b2
            · exact ok_root_8_3_1_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1975)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1975)
            · exact ok_root_8_3_1_b4
            · exact ok_root_8_3_1_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2314)
            · exact ok_root_8_3_1_b6
            · exact ok_root_8_3_1_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2316)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2315)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2315)
            · exact ok_root_8_3_1_b8
            · exact ok_root_8_3_1_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2316)
            · exact ok_root_8_3_1_b10
            · exact ok_root_8_3_1_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2317)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2317)
            · exact ok_root_8_3_1_b12
            · exact ok_root_8_3_1_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2327)
            · exact ok_root_8_3_1_b14
            · exact ok_root_8_3_1_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2346)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2329)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2328)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2328)
            · exact ok_root_8_3_1_b16
            · exact ok_root_8_3_1_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2329)
            · exact ok_root_8_3_1_b18
            · exact ok_root_8_3_1_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2330)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2330)
            · exact ok_root_8_3_1_b20
            · exact ok_root_8_3_1_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2345)
            · exact ok_root_8_3_1_b22
            · exact ok_root_8_3_1_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2346)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2346)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2346)
            · exact ok_root_8_3_1_b24
            · exact ok_root_8_3_1_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2346)
            · exact ok_root_8_3_1_b26
            · exact ok_root_8_3_1_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2347)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2347)
            · exact ok_root_8_3_1_b28
            · exact ok_root_8_3_1_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2348)
            · exact ok_root_8_3_1_b30
            · exact ok_root_8_3_1_b31

private theorem ok_root_8_3_2 : run_root_8_3 T5_2 suffix2348 = some suffix2349 := by decide +kernel

private theorem ok_root_8_3_3 : run_root_8_3 T5_3 suffix2349 = some suffix2349 := by decide +kernel

private theorem ok_root_8_3_4 : run_root_8_3 T5_4 suffix2349 = some suffix2349 := by decide +kernel

private theorem ok_root_8_3_5 : run_root_8_3 T5_5 suffix2349 = some suffix2349 := by decide +kernel

private theorem ok_root_8_3_6 : run_root_8_3 T5_6 suffix2349 = some suffix2349 := by decide +kernel

private theorem ok_root_8_3_7 : run_root_8_3 T5_7 suffix2349 = some suffix2349 := by decide +kernel

private theorem ok_root_8_3_8 : run_root_8_3 T5_8 suffix2349 = some suffix2349 := by decide +kernel

private theorem ok_root_8_3_9 : run_root_8_3 T5_9 suffix2349 = some suffix2349 := by decide +kernel

private theorem ok_root_8_3_10 : run_root_8_3 T5_10 suffix2349 = some suffix2349 := by decide +kernel

private theorem ok_root_8_3_11 : run_root_8_3 T5_11 suffix2349 = some suffix2355 := by decide +kernel

private theorem ok_root_8_3 : run_root_8 T4_3 suffix123 = some suffix2355 := by
  have h12 : allH [] run_root_8_3 suffix2355 = some suffix2355 := rfl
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
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_1.v).add T2_4.v).add T3_8.v).add T4_4.v).add v.v) T1_1 T2_4 T3_8 T4_4 v

private theorem ok_root_8_4_0_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_4.l.v).add T3_8.l.v).add T4_4.l.v).add T5_0.l.v) T1_1.l T2_4.l T3_8.l T4_4.l T5_0.l suffix2356 = some suffix2356 := by decide +kernel

private theorem ok_root_8_4_0_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_4.l.v).add T3_8.l.v).add T4_4.l.v).add T5_0.r.v) T1_1.l T2_4.l T3_8.l T4_4.l T5_0.r suffix2356 = some suffix2360 := by decide +kernel

private theorem ok_root_8_4_0_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_4.l.v).add T3_8.l.v).add T4_4.r.v).add T5_0.l.v) T1_1.l T2_4.l T3_8.l T4_4.r T5_0.l suffix2360 = some suffix2360 := by decide +kernel

private theorem ok_root_8_4_0_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_4.l.v).add T3_8.l.v).add T4_4.r.v).add T5_0.r.v) T1_1.l T2_4.l T3_8.l T4_4.r T5_0.r suffix2360 = some suffix2360 := by decide +kernel

private theorem ok_root_8_4_0_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_4.l.v).add T3_8.r.v).add T4_4.l.v).add T5_0.l.v) T1_1.l T2_4.l T3_8.r T4_4.l T5_0.l suffix2360 = some suffix2366 := by decide +kernel

private theorem ok_root_8_4_0_b5_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.l.l.v).add T3_8.r.l.v).add T4_4.l.l.v).add T5_0.r.l.v) T1_1.l.l T2_4.l.l T3_8.r.l T4_4.l.l T5_0.r.l suffix2367 = some suffix2368 := by decide +kernel

private theorem ok_root_8_4_0_b5_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.l.l.v).add T3_8.r.l.v).add T4_4.l.l.v).add T5_0.r.r.v) T1_1.l.l T2_4.l.l T3_8.r.l T4_4.l.l T5_0.r.r suffix2368 = some suffix2399 := by decide +kernel

private theorem ok_root_8_4_0_b5_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.l.l.v).add T3_8.r.l.v).add T4_4.l.r.v).add T5_0.r.l.v) T1_1.l.l T2_4.l.l T3_8.r.l T4_4.l.r T5_0.r.l suffix2399 = some suffix2399 := by decide +kernel

private theorem ok_root_8_4_0_b5_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.l.l.v).add T3_8.r.l.v).add T4_4.l.r.v).add T5_0.r.r.v) T1_1.l.l T2_4.l.l T3_8.r.l T4_4.l.r T5_0.r.r suffix2399 = some suffix2400 := by decide +kernel

private theorem ok_root_8_4_0_b5_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.l.l.v).add T3_8.r.r.v).add T4_4.l.l.v).add T5_0.r.l.v) T1_1.l.l T2_4.l.l T3_8.r.r T4_4.l.l T5_0.r.l suffix2400 = some suffix2433 := by decide +kernel

private theorem ok_root_8_4_0_b5_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.l.l.v).add T3_8.r.r.v).add T4_4.l.l.v).add T5_0.r.r.v) T1_1.l.l T2_4.l.l T3_8.r.r T4_4.l.l T5_0.r.r suffix2433 = some suffix2466 := by decide +kernel

private theorem ok_root_8_4_0_b5_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.l.l.v).add T3_8.r.r.v).add T4_4.l.r.v).add T5_0.r.l.v) T1_1.l.l T2_4.l.l T3_8.r.r T4_4.l.r T5_0.r.l suffix2466 = some suffix2467 := by decide +kernel

private theorem ok_root_8_4_0_b5_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.l.l.v).add T3_8.r.r.v).add T4_4.l.r.v).add T5_0.r.r.v) T1_1.l.l T2_4.l.l T3_8.r.r T4_4.l.r T5_0.r.r suffix2467 = some suffix2468 := by decide +kernel

private theorem ok_root_8_4_0_b5_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.l.r.v).add T3_8.r.l.v).add T4_4.l.l.v).add T5_0.r.l.v) T1_1.l.l T2_4.l.r T3_8.r.l T4_4.l.l T5_0.r.l suffix2468 = some suffix2469 := by decide +kernel

private theorem ok_root_8_4_0_b5_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.l.r.v).add T3_8.r.l.v).add T4_4.l.l.v).add T5_0.r.r.v) T1_1.l.l T2_4.l.r T3_8.r.l T4_4.l.l T5_0.r.r suffix2469 = some suffix2470 := by decide +kernel

private theorem ok_root_8_4_0_b5_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.l.r.v).add T3_8.r.l.v).add T4_4.l.r.v).add T5_0.r.l.v) T1_1.l.l T2_4.l.r T3_8.r.l T4_4.l.r T5_0.r.l suffix2470 = some suffix2470 := by decide +kernel

private theorem ok_root_8_4_0_b5_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.l.r.v).add T3_8.r.l.v).add T4_4.l.r.v).add T5_0.r.r.v) T1_1.l.l T2_4.l.r T3_8.r.l T4_4.l.r T5_0.r.r suffix2470 = some suffix2471 := by decide +kernel

private theorem ok_root_8_4_0_b5_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.l.r.v).add T3_8.r.r.v).add T4_4.l.l.v).add T5_0.r.l.v) T1_1.l.l T2_4.l.r T3_8.r.r T4_4.l.l T5_0.r.l suffix2471 = some suffix2494 := by decide +kernel

private theorem ok_root_8_4_0_b5_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.l.r.v).add T3_8.r.r.v).add T4_4.l.l.v).add T5_0.r.r.v) T1_1.l.l T2_4.l.r T3_8.r.r T4_4.l.l T5_0.r.r suffix2494 = some suffix2527 := by decide +kernel

private theorem ok_root_8_4_0_b5_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.l.r.v).add T3_8.r.r.v).add T4_4.l.r.v).add T5_0.r.l.v) T1_1.l.l T2_4.l.r T3_8.r.r T4_4.l.r T5_0.r.l suffix2527 = some suffix2528 := by decide +kernel

private theorem ok_root_8_4_0_b5_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.l.r.v).add T3_8.r.r.v).add T4_4.l.r.v).add T5_0.r.r.v) T1_1.l.l T2_4.l.r T3_8.r.r T4_4.l.r T5_0.r.r suffix2528 = some suffix2529 := by decide +kernel

private theorem ok_root_8_4_0_b5_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.l.l.v).add T3_8.r.l.v).add T4_4.l.l.v).add T5_0.r.l.v) T1_1.l.r T2_4.l.l T3_8.r.l T4_4.l.l T5_0.r.l suffix2529 = some suffix2530 := by decide +kernel

private theorem ok_root_8_4_0_b5_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.l.l.v).add T3_8.r.l.v).add T4_4.l.l.v).add T5_0.r.r.v) T1_1.l.r T2_4.l.l T3_8.r.l T4_4.l.l T5_0.r.r suffix2530 = some suffix2531 := by decide +kernel

private theorem ok_root_8_4_0_b5_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.l.l.v).add T3_8.r.l.v).add T4_4.l.r.v).add T5_0.r.l.v) T1_1.l.r T2_4.l.l T3_8.r.l T4_4.l.r T5_0.r.l suffix2531 = some suffix2531 := by decide +kernel

private theorem ok_root_8_4_0_b5_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.l.l.v).add T3_8.r.l.v).add T4_4.l.r.v).add T5_0.r.r.v) T1_1.l.r T2_4.l.l T3_8.r.l T4_4.l.r T5_0.r.r suffix2531 = some suffix2532 := by decide +kernel

private theorem ok_root_8_4_0_b5_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.l.l.v).add T3_8.r.r.v).add T4_4.l.l.v).add T5_0.r.l.v) T1_1.l.r T2_4.l.l T3_8.r.r T4_4.l.l T5_0.r.l suffix2532 = some suffix2555 := by decide +kernel

private theorem ok_root_8_4_0_b5_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.l.l.v).add T3_8.r.r.v).add T4_4.l.l.v).add T5_0.r.r.v) T1_1.l.r T2_4.l.l T3_8.r.r T4_4.l.l T5_0.r.r suffix2555 = some suffix2588 := by decide +kernel

private theorem ok_root_8_4_0_b5_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.l.l.v).add T3_8.r.r.v).add T4_4.l.r.v).add T5_0.r.l.v) T1_1.l.r T2_4.l.l T3_8.r.r T4_4.l.r T5_0.r.l suffix2588 = some suffix2589 := by decide +kernel

private theorem ok_root_8_4_0_b5_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.l.l.v).add T3_8.r.r.v).add T4_4.l.r.v).add T5_0.r.r.v) T1_1.l.r T2_4.l.l T3_8.r.r T4_4.l.r T5_0.r.r suffix2589 = some suffix2590 := by decide +kernel

private theorem ok_root_8_4_0_b5_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.l.r.v).add T3_8.r.l.v).add T4_4.l.l.v).add T5_0.r.l.v) T1_1.l.r T2_4.l.r T3_8.r.l T4_4.l.l T5_0.r.l suffix2590 = some suffix2591 := by decide +kernel

private theorem ok_root_8_4_0_b5_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.l.r.v).add T3_8.r.l.v).add T4_4.l.l.v).add T5_0.r.r.v) T1_1.l.r T2_4.l.r T3_8.r.l T4_4.l.l T5_0.r.r suffix2591 = some suffix2592 := by decide +kernel

private theorem ok_root_8_4_0_b5_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.l.r.v).add T3_8.r.l.v).add T4_4.l.r.v).add T5_0.r.l.v) T1_1.l.r T2_4.l.r T3_8.r.l T4_4.l.r T5_0.r.l suffix2592 = some suffix2592 := by decide +kernel

private theorem ok_root_8_4_0_b5_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.l.r.v).add T3_8.r.l.v).add T4_4.l.r.v).add T5_0.r.r.v) T1_1.l.r T2_4.l.r T3_8.r.l T4_4.l.r T5_0.r.r suffix2592 = some suffix2593 := by decide +kernel

private theorem ok_root_8_4_0_b5_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.l.r.v).add T3_8.r.r.v).add T4_4.l.l.v).add T5_0.r.l.v) T1_1.l.r T2_4.l.r T3_8.r.r T4_4.l.l T5_0.r.l suffix2593 = some suffix2613 := by decide +kernel

private theorem ok_root_8_4_0_b5_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.l.r.v).add T3_8.r.r.v).add T4_4.l.l.v).add T5_0.r.r.v) T1_1.l.r T2_4.l.r T3_8.r.r T4_4.l.l T5_0.r.r suffix2613 = some suffix2646 := by decide +kernel

private theorem ok_root_8_4_0_b5_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.l.r.v).add T3_8.r.r.v).add T4_4.l.r.v).add T5_0.r.l.v) T1_1.l.r T2_4.l.r T3_8.r.r T4_4.l.r T5_0.r.l suffix2646 = some suffix2647 := by decide +kernel

private theorem ok_root_8_4_0_b5_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.l.r.v).add T3_8.r.r.v).add T4_4.l.r.v).add T5_0.r.r.v) T1_1.l.r T2_4.l.r T3_8.r.r T4_4.l.r T5_0.r.r suffix2647 = some suffix2648 := by decide +kernel

private theorem ok_root_8_4_0_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_4.l.v).add T3_8.r.v).add T4_4.l.v).add T5_0.r.v) T1_1.l T2_4.l T3_8.r T4_4.l T5_0.r suffix2366 = some suffix2648 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_1.l T2_4.l T3_8.r T4_4.l T5_0.r suffix2367 = some suffix2648
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2529)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2468)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2400)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2399)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2368)
            · exact ok_root_8_4_0_b5_b0
            · exact ok_root_8_4_0_b5_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2399)
            · exact ok_root_8_4_0_b5_b2
            · exact ok_root_8_4_0_b5_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2466)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2433)
            · exact ok_root_8_4_0_b5_b4
            · exact ok_root_8_4_0_b5_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2467)
            · exact ok_root_8_4_0_b5_b6
            · exact ok_root_8_4_0_b5_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2471)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2470)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2469)
            · exact ok_root_8_4_0_b5_b8
            · exact ok_root_8_4_0_b5_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2470)
            · exact ok_root_8_4_0_b5_b10
            · exact ok_root_8_4_0_b5_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2527)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2494)
            · exact ok_root_8_4_0_b5_b12
            · exact ok_root_8_4_0_b5_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2528)
            · exact ok_root_8_4_0_b5_b14
            · exact ok_root_8_4_0_b5_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2590)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2532)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2531)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2530)
            · exact ok_root_8_4_0_b5_b16
            · exact ok_root_8_4_0_b5_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2531)
            · exact ok_root_8_4_0_b5_b18
            · exact ok_root_8_4_0_b5_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2588)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2555)
            · exact ok_root_8_4_0_b5_b20
            · exact ok_root_8_4_0_b5_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2589)
            · exact ok_root_8_4_0_b5_b22
            · exact ok_root_8_4_0_b5_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2593)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2592)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2591)
            · exact ok_root_8_4_0_b5_b24
            · exact ok_root_8_4_0_b5_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2592)
            · exact ok_root_8_4_0_b5_b26
            · exact ok_root_8_4_0_b5_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2646)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2613)
            · exact ok_root_8_4_0_b5_b28
            · exact ok_root_8_4_0_b5_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2647)
            · exact ok_root_8_4_0_b5_b30
            · exact ok_root_8_4_0_b5_b31

private theorem ok_root_8_4_0_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_4.l.v).add T3_8.r.v).add T4_4.r.v).add T5_0.l.v) T1_1.l T2_4.l T3_8.r T4_4.r T5_0.l suffix2648 = some suffix2648 := by decide +kernel

private theorem ok_root_8_4_0_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_4.l.v).add T3_8.r.v).add T4_4.r.v).add T5_0.r.v) T1_1.l T2_4.l T3_8.r T4_4.r T5_0.r suffix2648 = some suffix2651 := by decide +kernel

private theorem ok_root_8_4_0_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_4.r.v).add T3_8.l.v).add T4_4.l.v).add T5_0.l.v) T1_1.l T2_4.r T3_8.l T4_4.l T5_0.l suffix2651 = some suffix2651 := by decide +kernel

private theorem ok_root_8_4_0_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_4.r.v).add T3_8.l.v).add T4_4.l.v).add T5_0.r.v) T1_1.l T2_4.r T3_8.l T4_4.l T5_0.r suffix2651 = some suffix2651 := by decide +kernel

private theorem ok_root_8_4_0_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_4.r.v).add T3_8.l.v).add T4_4.r.v).add T5_0.l.v) T1_1.l T2_4.r T3_8.l T4_4.r T5_0.l suffix2651 = some suffix2651 := by decide +kernel

private theorem ok_root_8_4_0_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_4.r.v).add T3_8.l.v).add T4_4.r.v).add T5_0.r.v) T1_1.l T2_4.r T3_8.l T4_4.r T5_0.r suffix2651 = some suffix2651 := by decide +kernel

private theorem ok_root_8_4_0_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_4.r.v).add T3_8.r.v).add T4_4.l.v).add T5_0.l.v) T1_1.l T2_4.r T3_8.r T4_4.l T5_0.l suffix2651 = some suffix2652 := by decide +kernel

private theorem ok_root_8_4_0_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_4.r.v).add T3_8.r.v).add T4_4.l.v).add T5_0.r.v) T1_1.l T2_4.r T3_8.r T4_4.l T5_0.r suffix2652 = some suffix2661 := by decide +kernel

private theorem ok_root_8_4_0_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_4.r.v).add T3_8.r.v).add T4_4.r.v).add T5_0.l.v) T1_1.l T2_4.r T3_8.r T4_4.r T5_0.l suffix2661 = some suffix2661 := by decide +kernel

private theorem ok_root_8_4_0_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_4.r.v).add T3_8.r.v).add T4_4.r.v).add T5_0.r.v) T1_1.l T2_4.r T3_8.r T4_4.r T5_0.r suffix2661 = some suffix2661 := by decide +kernel

private theorem ok_root_8_4_0_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_4.l.v).add T3_8.l.v).add T4_4.l.v).add T5_0.l.v) T1_1.r T2_4.l T3_8.l T4_4.l T5_0.l suffix2661 = some suffix2661 := by decide +kernel

private theorem ok_root_8_4_0_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_4.l.v).add T3_8.l.v).add T4_4.l.v).add T5_0.r.v) T1_1.r T2_4.l T3_8.l T4_4.l T5_0.r suffix2661 = some suffix2662 := by decide +kernel

private theorem ok_root_8_4_0_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_4.l.v).add T3_8.l.v).add T4_4.r.v).add T5_0.l.v) T1_1.r T2_4.l T3_8.l T4_4.r T5_0.l suffix2662 = some suffix2662 := by decide +kernel

private theorem ok_root_8_4_0_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_4.l.v).add T3_8.l.v).add T4_4.r.v).add T5_0.r.v) T1_1.r T2_4.l T3_8.l T4_4.r T5_0.r suffix2662 = some suffix2662 := by decide +kernel

private theorem ok_root_8_4_0_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_4.l.v).add T3_8.r.v).add T4_4.l.v).add T5_0.l.v) T1_1.r T2_4.l T3_8.r T4_4.l T5_0.l suffix2662 = some suffix2663 := by decide +kernel

private theorem ok_root_8_4_0_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_4.l.v).add T3_8.r.v).add T4_4.l.v).add T5_0.r.v) T1_1.r T2_4.l T3_8.r T4_4.l T5_0.r suffix2663 = some suffix2673 := by decide +kernel

private theorem ok_root_8_4_0_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_4.l.v).add T3_8.r.v).add T4_4.r.v).add T5_0.l.v) T1_1.r T2_4.l T3_8.r T4_4.r T5_0.l suffix2673 = some suffix2673 := by decide +kernel

private theorem ok_root_8_4_0_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_4.l.v).add T3_8.r.v).add T4_4.r.v).add T5_0.r.v) T1_1.r T2_4.l T3_8.r T4_4.r T5_0.r suffix2673 = some suffix2673 := by decide +kernel

private theorem ok_root_8_4_0_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_4.r.v).add T3_8.l.v).add T4_4.l.v).add T5_0.l.v) T1_1.r T2_4.r T3_8.l T4_4.l T5_0.l suffix2673 = some suffix2673 := by decide +kernel

private theorem ok_root_8_4_0_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_4.r.v).add T3_8.l.v).add T4_4.l.v).add T5_0.r.v) T1_1.r T2_4.r T3_8.l T4_4.l T5_0.r suffix2673 = some suffix2673 := by decide +kernel

private theorem ok_root_8_4_0_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_4.r.v).add T3_8.l.v).add T4_4.r.v).add T5_0.l.v) T1_1.r T2_4.r T3_8.l T4_4.r T5_0.l suffix2673 = some suffix2673 := by decide +kernel

private theorem ok_root_8_4_0_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_4.r.v).add T3_8.l.v).add T4_4.r.v).add T5_0.r.v) T1_1.r T2_4.r T3_8.l T4_4.r T5_0.r suffix2673 = some suffix2673 := by decide +kernel

private theorem ok_root_8_4_0_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_4.r.v).add T3_8.r.v).add T4_4.l.v).add T5_0.l.v) T1_1.r T2_4.r T3_8.r T4_4.l T5_0.l suffix2673 = some suffix2673 := by decide +kernel

private theorem ok_root_8_4_0_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_4.r.v).add T3_8.r.v).add T4_4.l.v).add T5_0.r.v) T1_1.r T2_4.r T3_8.r T4_4.l T5_0.r suffix2673 = some suffix2678 := by decide +kernel

private theorem ok_root_8_4_0_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_4.r.v).add T3_8.r.v).add T4_4.r.v).add T5_0.l.v) T1_1.r T2_4.r T3_8.r T4_4.r T5_0.l suffix2678 = some suffix2678 := by decide +kernel

private theorem ok_root_8_4_0_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_4.r.v).add T3_8.r.v).add T4_4.r.v).add T5_0.r.v) T1_1.r T2_4.r T3_8.r T4_4.r T5_0.r suffix2678 = some suffix2678 := by decide +kernel

private theorem ok_root_8_4_0 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_1.v).add T2_4.v).add T3_8.v).add T4_4.v).add T5_0.v) T1_1 T2_4 T3_8 T4_4 T5_0 suffix2355 = some suffix2678 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_1 T2_4 T3_8 T4_4 T5_0 suffix2356 = some suffix2678
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2661)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2651)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2360)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2360)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2356)
            · exact ok_root_8_4_0_b0
            · exact ok_root_8_4_0_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2360)
            · exact ok_root_8_4_0_b2
            · exact ok_root_8_4_0_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2648)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2366)
            · exact ok_root_8_4_0_b4
            · exact ok_root_8_4_0_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2648)
            · exact ok_root_8_4_0_b6
            · exact ok_root_8_4_0_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2651)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2651)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2651)
            · exact ok_root_8_4_0_b8
            · exact ok_root_8_4_0_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2651)
            · exact ok_root_8_4_0_b10
            · exact ok_root_8_4_0_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2661)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2652)
            · exact ok_root_8_4_0_b12
            · exact ok_root_8_4_0_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2661)
            · exact ok_root_8_4_0_b14
            · exact ok_root_8_4_0_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2673)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2662)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2662)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2661)
            · exact ok_root_8_4_0_b16
            · exact ok_root_8_4_0_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2662)
            · exact ok_root_8_4_0_b18
            · exact ok_root_8_4_0_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2673)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2663)
            · exact ok_root_8_4_0_b20
            · exact ok_root_8_4_0_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2673)
            · exact ok_root_8_4_0_b22
            · exact ok_root_8_4_0_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2673)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2673)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2673)
            · exact ok_root_8_4_0_b24
            · exact ok_root_8_4_0_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2673)
            · exact ok_root_8_4_0_b26
            · exact ok_root_8_4_0_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2678)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2673)
            · exact ok_root_8_4_0_b28
            · exact ok_root_8_4_0_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2678)
            · exact ok_root_8_4_0_b30
            · exact ok_root_8_4_0_b31

private theorem ok_root_8_4_1_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_4.l.v).add T3_8.l.v).add T4_4.l.v).add T5_1.l.v) T1_1.l T2_4.l T3_8.l T4_4.l T5_1.l suffix2679 = some suffix2680 := by decide +kernel

private theorem ok_root_8_4_1_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_4.l.v).add T3_8.l.v).add T4_4.l.v).add T5_1.r.v) T1_1.l T2_4.l T3_8.l T4_4.l T5_1.r suffix2680 = some suffix2681 := by decide +kernel

private theorem ok_root_8_4_1_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_4.l.v).add T3_8.l.v).add T4_4.r.v).add T5_1.l.v) T1_1.l T2_4.l T3_8.l T4_4.r T5_1.l suffix2681 = some suffix2681 := by decide +kernel

private theorem ok_root_8_4_1_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_4.l.v).add T3_8.l.v).add T4_4.r.v).add T5_1.r.v) T1_1.l T2_4.l T3_8.l T4_4.r T5_1.r suffix2681 = some suffix2681 := by decide +kernel

private theorem ok_root_8_4_1_b4_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.l.l.v).add T3_8.r.l.v).add T4_4.l.l.v).add T5_1.l.l.v) T1_1.l.l T2_4.l.l T3_8.r.l T4_4.l.l T5_1.l.l suffix2682 = some suffix2715 := by decide +kernel

private theorem ok_root_8_4_1_b4_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.l.l.v).add T3_8.r.l.v).add T4_4.l.l.v).add T5_1.l.r.v) T1_1.l.l T2_4.l.l T3_8.r.l T4_4.l.l T5_1.l.r suffix2715 = some suffix2716 := by decide +kernel

private theorem ok_root_8_4_1_b4_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.l.l.v).add T3_8.r.l.v).add T4_4.l.r.v).add T5_1.l.l.v) T1_1.l.l T2_4.l.l T3_8.r.l T4_4.l.r T5_1.l.l suffix2716 = some suffix2717 := by decide +kernel

private theorem ok_root_8_4_1_b4_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.l.l.v).add T3_8.r.l.v).add T4_4.l.r.v).add T5_1.l.r.v) T1_1.l.l T2_4.l.l T3_8.r.l T4_4.l.r T5_1.l.r suffix2717 = some suffix2718 := by decide +kernel

private theorem ok_root_8_4_1_b4_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.l.l.v).add T3_8.r.r.v).add T4_4.l.l.v).add T5_1.l.l.v) T1_1.l.l T2_4.l.l T3_8.r.r T4_4.l.l T5_1.l.l suffix2718 = some suffix2751 := by decide +kernel

private theorem ok_root_8_4_1_b4_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.l.l.v).add T3_8.r.r.v).add T4_4.l.l.v).add T5_1.l.r.v) T1_1.l.l T2_4.l.l T3_8.r.r T4_4.l.l T5_1.l.r suffix2751 = some suffix2784 := by decide +kernel

private theorem ok_root_8_4_1_b4_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.l.l.v).add T3_8.r.r.v).add T4_4.l.r.v).add T5_1.l.l.v) T1_1.l.l T2_4.l.l T3_8.r.r T4_4.l.r T5_1.l.l suffix2784 = some suffix2817 := by decide +kernel

private theorem ok_root_8_4_1_b4_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.l.l.v).add T3_8.r.r.v).add T4_4.l.r.v).add T5_1.l.r.v) T1_1.l.l T2_4.l.l T3_8.r.r T4_4.l.r T5_1.l.r suffix2817 = some suffix2850 := by decide +kernel

private theorem ok_root_8_4_1_b4_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.l.r.v).add T3_8.r.l.v).add T4_4.l.l.v).add T5_1.l.l.v) T1_1.l.l T2_4.l.r T3_8.r.l T4_4.l.l T5_1.l.l suffix2850 = some suffix2851 := by decide +kernel

private theorem ok_root_8_4_1_b4_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.l.r.v).add T3_8.r.l.v).add T4_4.l.l.v).add T5_1.l.r.v) T1_1.l.l T2_4.l.r T3_8.r.l T4_4.l.l T5_1.l.r suffix2851 = some suffix2852 := by decide +kernel

private theorem ok_root_8_4_1_b4_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.l.r.v).add T3_8.r.l.v).add T4_4.l.r.v).add T5_1.l.l.v) T1_1.l.l T2_4.l.r T3_8.r.l T4_4.l.r T5_1.l.l suffix2852 = some suffix2853 := by decide +kernel

private theorem ok_root_8_4_1_b4_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.l.r.v).add T3_8.r.l.v).add T4_4.l.r.v).add T5_1.l.r.v) T1_1.l.l T2_4.l.r T3_8.r.l T4_4.l.r T5_1.l.r suffix2853 = some suffix2854 := by decide +kernel

private theorem ok_root_8_4_1_b4_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.l.r.v).add T3_8.r.r.v).add T4_4.l.l.v).add T5_1.l.l.v) T1_1.l.l T2_4.l.r T3_8.r.r T4_4.l.l T5_1.l.l suffix2854 = some suffix2887 := by decide +kernel

private theorem ok_root_8_4_1_b4_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.l.r.v).add T3_8.r.r.v).add T4_4.l.l.v).add T5_1.l.r.v) T1_1.l.l T2_4.l.r T3_8.r.r T4_4.l.l T5_1.l.r suffix2887 = some suffix2888 := by decide +kernel

private theorem ok_root_8_4_1_b4_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.l.r.v).add T3_8.r.r.v).add T4_4.l.r.v).add T5_1.l.l.v) T1_1.l.l T2_4.l.r T3_8.r.r T4_4.l.r T5_1.l.l suffix2888 = some suffix2889 := by decide +kernel

private theorem ok_root_8_4_1_b4_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.l.r.v).add T3_8.r.r.v).add T4_4.l.r.v).add T5_1.l.r.v) T1_1.l.l T2_4.l.r T3_8.r.r T4_4.l.r T5_1.l.r suffix2889 = some suffix2890 := by decide +kernel

private theorem ok_root_8_4_1_b4_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.l.l.v).add T3_8.r.l.v).add T4_4.l.l.v).add T5_1.l.l.v) T1_1.l.r T2_4.l.l T3_8.r.l T4_4.l.l T5_1.l.l suffix2890 = some suffix2891 := by decide +kernel

private theorem ok_root_8_4_1_b4_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.l.l.v).add T3_8.r.l.v).add T4_4.l.l.v).add T5_1.l.r.v) T1_1.l.r T2_4.l.l T3_8.r.l T4_4.l.l T5_1.l.r suffix2891 = some suffix2892 := by decide +kernel

private theorem ok_root_8_4_1_b4_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.l.l.v).add T3_8.r.l.v).add T4_4.l.r.v).add T5_1.l.l.v) T1_1.l.r T2_4.l.l T3_8.r.l T4_4.l.r T5_1.l.l suffix2892 = some suffix2893 := by decide +kernel

private theorem ok_root_8_4_1_b4_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.l.l.v).add T3_8.r.l.v).add T4_4.l.r.v).add T5_1.l.r.v) T1_1.l.r T2_4.l.l T3_8.r.l T4_4.l.r T5_1.l.r suffix2893 = some suffix2894 := by decide +kernel

private theorem ok_root_8_4_1_b4_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.l.l.v).add T3_8.r.r.v).add T4_4.l.l.v).add T5_1.l.l.v) T1_1.l.r T2_4.l.l T3_8.r.r T4_4.l.l T5_1.l.l suffix2894 = some suffix2927 := by decide +kernel

private theorem ok_root_8_4_1_b4_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.l.l.v).add T3_8.r.r.v).add T4_4.l.l.v).add T5_1.l.r.v) T1_1.l.r T2_4.l.l T3_8.r.r T4_4.l.l T5_1.l.r suffix2927 = some suffix2928 := by decide +kernel

private theorem ok_root_8_4_1_b4_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.l.l.v).add T3_8.r.r.v).add T4_4.l.r.v).add T5_1.l.l.v) T1_1.l.r T2_4.l.l T3_8.r.r T4_4.l.r T5_1.l.l suffix2928 = some suffix2929 := by decide +kernel

private theorem ok_root_8_4_1_b4_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.l.l.v).add T3_8.r.r.v).add T4_4.l.r.v).add T5_1.l.r.v) T1_1.l.r T2_4.l.l T3_8.r.r T4_4.l.r T5_1.l.r suffix2929 = some suffix2930 := by decide +kernel

private theorem ok_root_8_4_1_b4_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.l.r.v).add T3_8.r.l.v).add T4_4.l.l.v).add T5_1.l.l.v) T1_1.l.r T2_4.l.r T3_8.r.l T4_4.l.l T5_1.l.l suffix2930 = some suffix2931 := by decide +kernel

private theorem ok_root_8_4_1_b4_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.l.r.v).add T3_8.r.l.v).add T4_4.l.l.v).add T5_1.l.r.v) T1_1.l.r T2_4.l.r T3_8.r.l T4_4.l.l T5_1.l.r suffix2931 = some suffix2932 := by decide +kernel

private theorem ok_root_8_4_1_b4_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.l.r.v).add T3_8.r.l.v).add T4_4.l.r.v).add T5_1.l.l.v) T1_1.l.r T2_4.l.r T3_8.r.l T4_4.l.r T5_1.l.l suffix2932 = some suffix2933 := by decide +kernel

private theorem ok_root_8_4_1_b4_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.l.r.v).add T3_8.r.l.v).add T4_4.l.r.v).add T5_1.l.r.v) T1_1.l.r T2_4.l.r T3_8.r.l T4_4.l.r T5_1.l.r suffix2933 = some suffix2934 := by decide +kernel

private theorem ok_root_8_4_1_b4_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.l.r.v).add T3_8.r.r.v).add T4_4.l.l.v).add T5_1.l.l.v) T1_1.l.r T2_4.l.r T3_8.r.r T4_4.l.l T5_1.l.l suffix2934 = some suffix2967 := by decide +kernel

private theorem ok_root_8_4_1_b4_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.l.r.v).add T3_8.r.r.v).add T4_4.l.l.v).add T5_1.l.r.v) T1_1.l.r T2_4.l.r T3_8.r.r T4_4.l.l T5_1.l.r suffix2967 = some suffix2968 := by decide +kernel

private theorem ok_root_8_4_1_b4_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.l.r.v).add T3_8.r.r.v).add T4_4.l.r.v).add T5_1.l.l.v) T1_1.l.r T2_4.l.r T3_8.r.r T4_4.l.r T5_1.l.l suffix2968 = some suffix2969 := by decide +kernel

private theorem ok_root_8_4_1_b4_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.l.r.v).add T3_8.r.r.v).add T4_4.l.r.v).add T5_1.l.r.v) T1_1.l.r T2_4.l.r T3_8.r.r T4_4.l.r T5_1.l.r suffix2969 = some suffix2970 := by decide +kernel

private theorem ok_root_8_4_1_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_4.l.v).add T3_8.r.v).add T4_4.l.v).add T5_1.l.v) T1_1.l T2_4.l T3_8.r T4_4.l T5_1.l suffix2681 = some suffix2970 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_1.l T2_4.l T3_8.r T4_4.l T5_1.l suffix2682 = some suffix2970
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2890)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2850)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2718)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2716)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2715)
            · exact ok_root_8_4_1_b4_b0
            · exact ok_root_8_4_1_b4_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2717)
            · exact ok_root_8_4_1_b4_b2
            · exact ok_root_8_4_1_b4_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2784)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2751)
            · exact ok_root_8_4_1_b4_b4
            · exact ok_root_8_4_1_b4_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2817)
            · exact ok_root_8_4_1_b4_b6
            · exact ok_root_8_4_1_b4_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2854)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2852)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2851)
            · exact ok_root_8_4_1_b4_b8
            · exact ok_root_8_4_1_b4_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2853)
            · exact ok_root_8_4_1_b4_b10
            · exact ok_root_8_4_1_b4_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2888)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2887)
            · exact ok_root_8_4_1_b4_b12
            · exact ok_root_8_4_1_b4_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2889)
            · exact ok_root_8_4_1_b4_b14
            · exact ok_root_8_4_1_b4_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2930)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2894)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2892)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2891)
            · exact ok_root_8_4_1_b4_b16
            · exact ok_root_8_4_1_b4_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2893)
            · exact ok_root_8_4_1_b4_b18
            · exact ok_root_8_4_1_b4_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2928)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2927)
            · exact ok_root_8_4_1_b4_b20
            · exact ok_root_8_4_1_b4_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2929)
            · exact ok_root_8_4_1_b4_b22
            · exact ok_root_8_4_1_b4_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2934)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2932)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2931)
            · exact ok_root_8_4_1_b4_b24
            · exact ok_root_8_4_1_b4_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2933)
            · exact ok_root_8_4_1_b4_b26
            · exact ok_root_8_4_1_b4_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2968)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2967)
            · exact ok_root_8_4_1_b4_b28
            · exact ok_root_8_4_1_b4_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2969)
            · exact ok_root_8_4_1_b4_b30
            · exact ok_root_8_4_1_b4_b31

private theorem ok_root_8_4_1_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_4.l.v).add T3_8.r.v).add T4_4.l.v).add T5_1.r.v) T1_1.l T2_4.l T3_8.r T4_4.l T5_1.r suffix2970 = some suffix2984 := by decide +kernel

private theorem ok_root_8_4_1_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_4.l.v).add T3_8.r.v).add T4_4.r.v).add T5_1.l.v) T1_1.l T2_4.l T3_8.r T4_4.r T5_1.l suffix2984 = some suffix2995 := by decide +kernel

private theorem ok_root_8_4_1_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_4.l.v).add T3_8.r.v).add T4_4.r.v).add T5_1.r.v) T1_1.l T2_4.l T3_8.r T4_4.r T5_1.r suffix2995 = some suffix2996 := by decide +kernel

private theorem ok_root_8_4_1_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_4.r.v).add T3_8.l.v).add T4_4.l.v).add T5_1.l.v) T1_1.l T2_4.r T3_8.l T4_4.l T5_1.l suffix2996 = some suffix2996 := by decide +kernel

private theorem ok_root_8_4_1_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_4.r.v).add T3_8.l.v).add T4_4.l.v).add T5_1.r.v) T1_1.l T2_4.r T3_8.l T4_4.l T5_1.r suffix2996 = some suffix2996 := by decide +kernel

private theorem ok_root_8_4_1_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_4.r.v).add T3_8.l.v).add T4_4.r.v).add T5_1.l.v) T1_1.l T2_4.r T3_8.l T4_4.r T5_1.l suffix2996 = some suffix2996 := by decide +kernel

private theorem ok_root_8_4_1_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_4.r.v).add T3_8.l.v).add T4_4.r.v).add T5_1.r.v) T1_1.l T2_4.r T3_8.l T4_4.r T5_1.r suffix2996 = some suffix2996 := by decide +kernel

private theorem ok_root_8_4_1_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_4.r.v).add T3_8.r.v).add T4_4.l.v).add T5_1.l.v) T1_1.l T2_4.r T3_8.r T4_4.l T5_1.l suffix2996 = some suffix3007 := by decide +kernel

private theorem ok_root_8_4_1_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_4.r.v).add T3_8.r.v).add T4_4.l.v).add T5_1.r.v) T1_1.l T2_4.r T3_8.r T4_4.l T5_1.r suffix3007 = some suffix3008 := by decide +kernel

private theorem ok_root_8_4_1_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_4.r.v).add T3_8.r.v).add T4_4.r.v).add T5_1.l.v) T1_1.l T2_4.r T3_8.r T4_4.r T5_1.l suffix3008 = some suffix3009 := by decide +kernel

private theorem ok_root_8_4_1_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_4.r.v).add T3_8.r.v).add T4_4.r.v).add T5_1.r.v) T1_1.l T2_4.r T3_8.r T4_4.r T5_1.r suffix3009 = some suffix3010 := by decide +kernel

private theorem ok_root_8_4_1_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_4.l.v).add T3_8.l.v).add T4_4.l.v).add T5_1.l.v) T1_1.r T2_4.l T3_8.l T4_4.l T5_1.l suffix3010 = some suffix3011 := by decide +kernel

private theorem ok_root_8_4_1_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_4.l.v).add T3_8.l.v).add T4_4.l.v).add T5_1.r.v) T1_1.r T2_4.l T3_8.l T4_4.l T5_1.r suffix3011 = some suffix3011 := by decide +kernel

private theorem ok_root_8_4_1_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_4.l.v).add T3_8.l.v).add T4_4.r.v).add T5_1.l.v) T1_1.r T2_4.l T3_8.l T4_4.r T5_1.l suffix3011 = some suffix3011 := by decide +kernel

private theorem ok_root_8_4_1_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_4.l.v).add T3_8.l.v).add T4_4.r.v).add T5_1.r.v) T1_1.r T2_4.l T3_8.l T4_4.r T5_1.r suffix3011 = some suffix3011 := by decide +kernel

private theorem ok_root_8_4_1_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_4.l.v).add T3_8.r.v).add T4_4.l.v).add T5_1.l.v) T1_1.r T2_4.l T3_8.r T4_4.l T5_1.l suffix3011 = some suffix3025 := by decide +kernel

private theorem ok_root_8_4_1_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_4.l.v).add T3_8.r.v).add T4_4.l.v).add T5_1.r.v) T1_1.r T2_4.l T3_8.r T4_4.l T5_1.r suffix3025 = some suffix3026 := by decide +kernel

private theorem ok_root_8_4_1_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_4.l.v).add T3_8.r.v).add T4_4.r.v).add T5_1.l.v) T1_1.r T2_4.l T3_8.r T4_4.r T5_1.l suffix3026 = some suffix3027 := by decide +kernel

private theorem ok_root_8_4_1_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_4.l.v).add T3_8.r.v).add T4_4.r.v).add T5_1.r.v) T1_1.r T2_4.l T3_8.r T4_4.r T5_1.r suffix3027 = some suffix3028 := by decide +kernel

private theorem ok_root_8_4_1_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_4.r.v).add T3_8.l.v).add T4_4.l.v).add T5_1.l.v) T1_1.r T2_4.r T3_8.l T4_4.l T5_1.l suffix3028 = some suffix3028 := by decide +kernel

private theorem ok_root_8_4_1_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_4.r.v).add T3_8.l.v).add T4_4.l.v).add T5_1.r.v) T1_1.r T2_4.r T3_8.l T4_4.l T5_1.r suffix3028 = some suffix3028 := by decide +kernel

private theorem ok_root_8_4_1_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_4.r.v).add T3_8.l.v).add T4_4.r.v).add T5_1.l.v) T1_1.r T2_4.r T3_8.l T4_4.r T5_1.l suffix3028 = some suffix3028 := by decide +kernel

private theorem ok_root_8_4_1_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_4.r.v).add T3_8.l.v).add T4_4.r.v).add T5_1.r.v) T1_1.r T2_4.r T3_8.l T4_4.r T5_1.r suffix3028 = some suffix3028 := by decide +kernel

private theorem ok_root_8_4_1_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_4.r.v).add T3_8.r.v).add T4_4.l.v).add T5_1.l.v) T1_1.r T2_4.r T3_8.r T4_4.l T5_1.l suffix3028 = some suffix3029 := by decide +kernel

private theorem ok_root_8_4_1_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_4.r.v).add T3_8.r.v).add T4_4.l.v).add T5_1.r.v) T1_1.r T2_4.r T3_8.r T4_4.l T5_1.r suffix3029 = some suffix3030 := by decide +kernel

private theorem ok_root_8_4_1_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_4.r.v).add T3_8.r.v).add T4_4.r.v).add T5_1.l.v) T1_1.r T2_4.r T3_8.r T4_4.r T5_1.l suffix3030 = some suffix3031 := by decide +kernel

private theorem ok_root_8_4_1_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_4.r.v).add T3_8.r.v).add T4_4.r.v).add T5_1.r.v) T1_1.r T2_4.r T3_8.r T4_4.r T5_1.r suffix3031 = some suffix3032 := by decide +kernel

private theorem ok_root_8_4_1 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_1.v).add T2_4.v).add T3_8.v).add T4_4.v).add T5_1.v) T1_1 T2_4 T3_8 T4_4 T5_1 suffix2678 = some suffix3032 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_1 T2_4 T3_8 T4_4 T5_1 suffix2679 = some suffix3032
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3010)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2996)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2681)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2681)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2680)
            · exact ok_root_8_4_1_b0
            · exact ok_root_8_4_1_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2681)
            · exact ok_root_8_4_1_b2
            · exact ok_root_8_4_1_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2984)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2970)
            · exact ok_root_8_4_1_b4
            · exact ok_root_8_4_1_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2995)
            · exact ok_root_8_4_1_b6
            · exact ok_root_8_4_1_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2996)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2996)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2996)
            · exact ok_root_8_4_1_b8
            · exact ok_root_8_4_1_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2996)
            · exact ok_root_8_4_1_b10
            · exact ok_root_8_4_1_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3008)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3007)
            · exact ok_root_8_4_1_b12
            · exact ok_root_8_4_1_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3009)
            · exact ok_root_8_4_1_b14
            · exact ok_root_8_4_1_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3028)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3011)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3011)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3011)
            · exact ok_root_8_4_1_b16
            · exact ok_root_8_4_1_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3011)
            · exact ok_root_8_4_1_b18
            · exact ok_root_8_4_1_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3026)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3025)
            · exact ok_root_8_4_1_b20
            · exact ok_root_8_4_1_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3027)
            · exact ok_root_8_4_1_b22
            · exact ok_root_8_4_1_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3028)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3028)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3028)
            · exact ok_root_8_4_1_b24
            · exact ok_root_8_4_1_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3028)
            · exact ok_root_8_4_1_b26
            · exact ok_root_8_4_1_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3030)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3029)
            · exact ok_root_8_4_1_b28
            · exact ok_root_8_4_1_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3031)
            · exact ok_root_8_4_1_b30
            · exact ok_root_8_4_1_b31

private theorem ok_root_8_4_2 : run_root_8_4 T5_2 suffix3032 = some suffix3035 := by decide +kernel

private theorem ok_root_8_4_3 : run_root_8_4 T5_3 suffix3035 = some suffix3035 := by decide +kernel

private theorem ok_root_8_4_4 : run_root_8_4 T5_4 suffix3035 = some suffix3035 := by decide +kernel

private theorem ok_root_8_4_5 : run_root_8_4 T5_5 suffix3035 = some suffix3035 := by decide +kernel

private theorem ok_root_8_4_6 : run_root_8_4 T5_6 suffix3035 = some suffix3035 := by decide +kernel

private theorem ok_root_8_4_7 : run_root_8_4 T5_7 suffix3035 = some suffix3035 := by decide +kernel

private theorem ok_root_8_4_8 : run_root_8_4 T5_8 suffix3035 = some suffix3035 := by decide +kernel

private theorem ok_root_8_4_9 : run_root_8_4 T5_9 suffix3035 = some suffix3035 := by decide +kernel

private theorem ok_root_8_4_10 : run_root_8_4 T5_10 suffix3035 = some suffix3035 := by decide +kernel

private theorem ok_root_8_4_11 : run_root_8_4 T5_11 suffix3035 = some suffix3036 := by decide +kernel

private theorem ok_root_8_4 : run_root_8 T4_4 suffix2355 = some suffix3036 := by
  have h12 : allH [] run_root_8_4 suffix3036 = some suffix3036 := rfl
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

private theorem ok_root_8_5 : run_root_8 T4_5 suffix3036 = some suffix3039 := by decide +kernel

private theorem ok_root_8_6 : run_root_8 T4_6 suffix3039 = some suffix3039 := by decide +kernel

private theorem ok_root_8_7 : run_root_8 T4_7 suffix3039 = some suffix3039 := by decide +kernel

private theorem ok_root_8_8 : run_root_8 T4_8 suffix3039 = some suffix3039 := by decide +kernel

private theorem ok_root_8_9 : run_root_8 T4_9 suffix3039 = some suffix3039 := by decide +kernel

private theorem ok_root_8_10 : run_root_8 T4_10 suffix3039 = some suffix3039 := by decide +kernel

private theorem ok_root_8_11 : run_root_8 T4_11 suffix3039 = some suffix3039 := by decide +kernel

private theorem ok_root_8 : run_root T3_8 suffix110 = some suffix3039 := by
  have h12 : allH [] run_root_8 suffix3039 = some suffix3039 := rfl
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
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_1.v).add T2_4.v).add T3_9.v).add v.v) T1_1 T2_4 T3_9 v L5

private theorem ok_root_9_0 : run_root_9 T4_0 suffix3039 = some suffix3039 := by decide +kernel

private theorem ok_root_9_1 : run_root_9 T4_1 suffix3039 = some suffix3039 := by decide +kernel

private theorem ok_root_9_2 : run_root_9 T4_2 suffix3039 = some suffix3043 := by decide +kernel

private noncomputable def run_root_9_3 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_1.v).add T2_4.v).add T3_9.v).add T4_3.v).add v.v) T1_1 T2_4 T3_9 T4_3 v

private theorem ok_root_9_3_0_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_4.l.v).add T3_9.l.v).add T4_3.l.v).add T5_0.l.v) T1_1.l T2_4.l T3_9.l T4_3.l T5_0.l suffix3044 = some suffix3057 := by decide +kernel

private theorem ok_root_9_3_0_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_4.l.v).add T3_9.l.v).add T4_3.l.v).add T5_0.r.v) T1_1.l T2_4.l T3_9.l T4_3.l T5_0.r suffix3057 = some suffix3181 := by decide +kernel

private theorem ok_root_9_3_0_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_4.l.v).add T3_9.l.v).add T4_3.r.v).add T5_0.l.v) T1_1.l T2_4.l T3_9.l T4_3.r T5_0.l suffix3181 = some suffix3331 := by decide +kernel

private theorem ok_root_9_3_0_b3_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.l.l.v).add T3_9.l.l.v).add T4_3.r.l.v).add T5_0.r.l.v) T1_1.l.l T2_4.l.l T3_9.l.l T4_3.r.l T5_0.r.l suffix3332 = some suffix3365 := by decide +kernel

private theorem ok_root_9_3_0_b3_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.l.l.v).add T3_9.l.l.v).add T4_3.r.l.v).add T5_0.r.r.v) T1_1.l.l T2_4.l.l T3_9.l.l T4_3.r.l T5_0.r.r suffix3365 = some suffix3398 := by decide +kernel

private theorem ok_root_9_3_0_b3_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.l.l.v).add T3_9.l.l.v).add T4_3.r.r.v).add T5_0.r.l.v) T1_1.l.l T2_4.l.l T3_9.l.l T4_3.r.r T5_0.r.l suffix3398 = some suffix3431 := by decide +kernel

private theorem ok_root_9_3_0_b3_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.l.l.v).add T3_9.l.l.v).add T4_3.r.r.v).add T5_0.r.r.v) T1_1.l.l T2_4.l.l T3_9.l.l T4_3.r.r T5_0.r.r suffix3431 = some suffix3464 := by decide +kernel

private theorem ok_root_9_3_0_b3_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.l.l.v).add T3_9.l.r.v).add T4_3.r.l.v).add T5_0.r.l.v) T1_1.l.l T2_4.l.l T3_9.l.r T4_3.r.l T5_0.r.l suffix3464 = some suffix3485 := by decide +kernel

private theorem ok_root_9_3_0_b3_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.l.l.v).add T3_9.l.r.v).add T4_3.r.l.v).add T5_0.r.r.v) T1_1.l.l T2_4.l.l T3_9.l.r T4_3.r.l T5_0.r.r suffix3485 = some suffix3510 := by decide +kernel

private theorem ok_root_9_3_0_b3_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.l.l.v).add T3_9.l.r.v).add T4_3.r.r.v).add T5_0.r.l.v) T1_1.l.l T2_4.l.l T3_9.l.r T4_3.r.r T5_0.r.l suffix3510 = some suffix3541 := by decide +kernel

private theorem ok_root_9_3_0_b3_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.l.l.v).add T3_9.l.r.v).add T4_3.r.r.v).add T5_0.r.r.v) T1_1.l.l T2_4.l.l T3_9.l.r T4_3.r.r T5_0.r.r suffix3541 = some suffix3574 := by decide +kernel

private theorem ok_root_9_3_0_b3_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.l.r.v).add T3_9.l.l.v).add T4_3.r.l.v).add T5_0.r.l.v) T1_1.l.l T2_4.l.r T3_9.l.l T4_3.r.l T5_0.r.l suffix3574 = some suffix3607 := by decide +kernel

private theorem ok_root_9_3_0_b3_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.l.r.v).add T3_9.l.l.v).add T4_3.r.l.v).add T5_0.r.r.v) T1_1.l.l T2_4.l.r T3_9.l.l T4_3.r.l T5_0.r.r suffix3607 = some suffix3640 := by decide +kernel

private theorem ok_root_9_3_0_b3_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.l.r.v).add T3_9.l.l.v).add T4_3.r.r.v).add T5_0.r.l.v) T1_1.l.l T2_4.l.r T3_9.l.l T4_3.r.r T5_0.r.l suffix3640 = some suffix3673 := by decide +kernel

private theorem ok_root_9_3_0_b3_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.l.r.v).add T3_9.l.l.v).add T4_3.r.r.v).add T5_0.r.r.v) T1_1.l.l T2_4.l.r T3_9.l.l T4_3.r.r T5_0.r.r suffix3673 = some suffix3706 := by decide +kernel

private theorem ok_root_9_3_0_b3_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.l.r.v).add T3_9.l.r.v).add T4_3.r.l.v).add T5_0.r.l.v) T1_1.l.l T2_4.l.r T3_9.l.r T4_3.r.l T5_0.r.l suffix3706 = some suffix3729 := by decide +kernel

private theorem ok_root_9_3_0_b3_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.l.r.v).add T3_9.l.r.v).add T4_3.r.l.v).add T5_0.r.r.v) T1_1.l.l T2_4.l.r T3_9.l.r T4_3.r.l T5_0.r.r suffix3729 = some suffix3754 := by decide +kernel

private theorem ok_root_9_3_0_b3_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.l.r.v).add T3_9.l.r.v).add T4_3.r.r.v).add T5_0.r.l.v) T1_1.l.l T2_4.l.r T3_9.l.r T4_3.r.r T5_0.r.l suffix3754 = some suffix3787 := by decide +kernel

private theorem ok_root_9_3_0_b3_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.l.r.v).add T3_9.l.r.v).add T4_3.r.r.v).add T5_0.r.r.v) T1_1.l.l T2_4.l.r T3_9.l.r T4_3.r.r T5_0.r.r suffix3787 = some suffix3820 := by decide +kernel

private theorem ok_root_9_3_0_b3_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.l.l.v).add T3_9.l.l.v).add T4_3.r.l.v).add T5_0.r.l.v) T1_1.l.r T2_4.l.l T3_9.l.l T4_3.r.l T5_0.r.l suffix3820 = some suffix3849 := by decide +kernel

private theorem ok_root_9_3_0_b3_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.l.l.v).add T3_9.l.l.v).add T4_3.r.l.v).add T5_0.r.r.v) T1_1.l.r T2_4.l.l T3_9.l.l T4_3.r.l T5_0.r.r suffix3849 = some suffix3882 := by decide +kernel

private theorem ok_root_9_3_0_b3_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.l.l.v).add T3_9.l.l.v).add T4_3.r.r.v).add T5_0.r.l.v) T1_1.l.r T2_4.l.l T3_9.l.l T4_3.r.r T5_0.r.l suffix3882 = some suffix3913 := by decide +kernel

private theorem ok_root_9_3_0_b3_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.l.l.v).add T3_9.l.l.v).add T4_3.r.r.v).add T5_0.r.r.v) T1_1.l.r T2_4.l.l T3_9.l.l T4_3.r.r T5_0.r.r suffix3913 = some suffix3946 := by decide +kernel

private theorem ok_root_9_3_0_b3_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.l.l.v).add T3_9.l.r.v).add T4_3.r.l.v).add T5_0.r.l.v) T1_1.l.r T2_4.l.l T3_9.l.r T4_3.r.l T5_0.r.l suffix3946 = some suffix3951 := by decide +kernel

private theorem ok_root_9_3_0_b3_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.l.l.v).add T3_9.l.r.v).add T4_3.r.l.v).add T5_0.r.r.v) T1_1.l.r T2_4.l.l T3_9.l.r T4_3.r.l T5_0.r.r suffix3951 = some suffix3952 := by decide +kernel

private theorem ok_root_9_3_0_b3_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.l.l.v).add T3_9.l.r.v).add T4_3.r.r.v).add T5_0.r.l.v) T1_1.l.r T2_4.l.l T3_9.l.r T4_3.r.r T5_0.r.l suffix3952 = some suffix3963 := by decide +kernel

private theorem ok_root_9_3_0_b3_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.l.l.v).add T3_9.l.r.v).add T4_3.r.r.v).add T5_0.r.r.v) T1_1.l.r T2_4.l.l T3_9.l.r T4_3.r.r T5_0.r.r suffix3963 = some suffix3992 := by decide +kernel

private theorem ok_root_9_3_0_b3_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.l.r.v).add T3_9.l.l.v).add T4_3.r.l.v).add T5_0.r.l.v) T1_1.l.r T2_4.l.r T3_9.l.l T4_3.r.l T5_0.r.l suffix3992 = some suffix4025 := by decide +kernel

private theorem ok_root_9_3_0_b3_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.l.r.v).add T3_9.l.l.v).add T4_3.r.l.v).add T5_0.r.r.v) T1_1.l.r T2_4.l.r T3_9.l.l T4_3.r.l T5_0.r.r suffix4025 = some suffix4058 := by decide +kernel

private theorem ok_root_9_3_0_b3_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.l.r.v).add T3_9.l.l.v).add T4_3.r.r.v).add T5_0.r.l.v) T1_1.l.r T2_4.l.r T3_9.l.l T4_3.r.r T5_0.r.l suffix4058 = some suffix4091 := by decide +kernel

private theorem ok_root_9_3_0_b3_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.l.r.v).add T3_9.l.l.v).add T4_3.r.r.v).add T5_0.r.r.v) T1_1.l.r T2_4.l.r T3_9.l.l T4_3.r.r T5_0.r.r suffix4091 = some suffix4124 := by decide +kernel

private theorem ok_root_9_3_0_b3_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.l.r.v).add T3_9.l.r.v).add T4_3.r.l.v).add T5_0.r.l.v) T1_1.l.r T2_4.l.r T3_9.l.r T4_3.r.l T5_0.r.l suffix4124 = some suffix4141 := by decide +kernel

private theorem ok_root_9_3_0_b3_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.l.r.v).add T3_9.l.r.v).add T4_3.r.l.v).add T5_0.r.r.v) T1_1.l.r T2_4.l.r T3_9.l.r T4_3.r.l T5_0.r.r suffix4141 = some suffix4166 := by decide +kernel

private theorem ok_root_9_3_0_b3_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.l.r.v).add T3_9.l.r.v).add T4_3.r.r.v).add T5_0.r.l.v) T1_1.l.r T2_4.l.r T3_9.l.r T4_3.r.r T5_0.r.l suffix4166 = some suffix4197 := by decide +kernel

private theorem ok_root_9_3_0_b3_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.l.r.v).add T3_9.l.r.v).add T4_3.r.r.v).add T5_0.r.r.v) T1_1.l.r T2_4.l.r T3_9.l.r T4_3.r.r T5_0.r.r suffix4197 = some suffix4230 := by decide +kernel

private theorem ok_root_9_3_0_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_4.l.v).add T3_9.l.v).add T4_3.r.v).add T5_0.r.v) T1_1.l T2_4.l T3_9.l T4_3.r T5_0.r suffix3331 = some suffix4230 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_1.l T2_4.l T3_9.l T4_3.r T5_0.r suffix3332 = some suffix4230
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3820)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3574)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3464)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3398)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3365)
            · exact ok_root_9_3_0_b3_b0
            · exact ok_root_9_3_0_b3_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3431)
            · exact ok_root_9_3_0_b3_b2
            · exact ok_root_9_3_0_b3_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3510)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3485)
            · exact ok_root_9_3_0_b3_b4
            · exact ok_root_9_3_0_b3_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3541)
            · exact ok_root_9_3_0_b3_b6
            · exact ok_root_9_3_0_b3_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3706)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3640)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3607)
            · exact ok_root_9_3_0_b3_b8
            · exact ok_root_9_3_0_b3_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3673)
            · exact ok_root_9_3_0_b3_b10
            · exact ok_root_9_3_0_b3_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3754)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3729)
            · exact ok_root_9_3_0_b3_b12
            · exact ok_root_9_3_0_b3_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3787)
            · exact ok_root_9_3_0_b3_b14
            · exact ok_root_9_3_0_b3_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3992)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3946)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3882)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3849)
            · exact ok_root_9_3_0_b3_b16
            · exact ok_root_9_3_0_b3_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3913)
            · exact ok_root_9_3_0_b3_b18
            · exact ok_root_9_3_0_b3_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3952)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3951)
            · exact ok_root_9_3_0_b3_b20
            · exact ok_root_9_3_0_b3_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3963)
            · exact ok_root_9_3_0_b3_b22
            · exact ok_root_9_3_0_b3_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4124)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4058)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4025)
            · exact ok_root_9_3_0_b3_b24
            · exact ok_root_9_3_0_b3_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4091)
            · exact ok_root_9_3_0_b3_b26
            · exact ok_root_9_3_0_b3_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4166)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4141)
            · exact ok_root_9_3_0_b3_b28
            · exact ok_root_9_3_0_b3_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4197)
            · exact ok_root_9_3_0_b3_b30
            · exact ok_root_9_3_0_b3_b31

private theorem ok_root_9_3_0_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_4.l.v).add T3_9.r.v).add T4_3.l.v).add T5_0.l.v) T1_1.l T2_4.l T3_9.r T4_3.l T5_0.l suffix4230 = some suffix4230 := by decide +kernel

private theorem ok_root_9_3_0_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_4.l.v).add T3_9.r.v).add T4_3.l.v).add T5_0.r.v) T1_1.l T2_4.l T3_9.r T4_3.l T5_0.r suffix4230 = some suffix4231 := by decide +kernel

private theorem ok_root_9_3_0_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_4.l.v).add T3_9.r.v).add T4_3.r.v).add T5_0.l.v) T1_1.l T2_4.l T3_9.r T4_3.r T5_0.l suffix4231 = some suffix4235 := by decide +kernel

private theorem ok_root_9_3_0_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_4.l.v).add T3_9.r.v).add T4_3.r.v).add T5_0.r.v) T1_1.l T2_4.l T3_9.r T4_3.r T5_0.r suffix4235 = some suffix4278 := by decide +kernel

private theorem ok_root_9_3_0_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_4.r.v).add T3_9.l.v).add T4_3.l.v).add T5_0.l.v) T1_1.l T2_4.r T3_9.l T4_3.l T5_0.l suffix4278 = some suffix4281 := by decide +kernel

private theorem ok_root_9_3_0_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_4.r.v).add T3_9.l.v).add T4_3.l.v).add T5_0.r.v) T1_1.l T2_4.r T3_9.l T4_3.l T5_0.r suffix4281 = some suffix4290 := by decide +kernel

private theorem ok_root_9_3_0_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_4.r.v).add T3_9.l.v).add T4_3.r.v).add T5_0.l.v) T1_1.l T2_4.r T3_9.l T4_3.r T5_0.l suffix4290 = some suffix4299 := by decide +kernel

private theorem ok_root_9_3_0_b11_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.r.l.v).add T3_9.l.l.v).add T4_3.r.l.v).add T5_0.r.l.v) T1_1.l.l T2_4.r.l T3_9.l.l T4_3.r.l T5_0.r.l suffix4300 = some suffix4314 := by decide +kernel

private theorem ok_root_9_3_0_b11_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.r.l.v).add T3_9.l.l.v).add T4_3.r.l.v).add T5_0.r.r.v) T1_1.l.l T2_4.r.l T3_9.l.l T4_3.r.l T5_0.r.r suffix4314 = some suffix4315 := by decide +kernel

private theorem ok_root_9_3_0_b11_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.r.l.v).add T3_9.l.l.v).add T4_3.r.r.v).add T5_0.r.l.v) T1_1.l.l T2_4.r.l T3_9.l.l T4_3.r.r T5_0.r.l suffix4315 = some suffix4338 := by decide +kernel

private theorem ok_root_9_3_0_b11_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.r.l.v).add T3_9.l.l.v).add T4_3.r.r.v).add T5_0.r.r.v) T1_1.l.l T2_4.r.l T3_9.l.l T4_3.r.r T5_0.r.r suffix4338 = some suffix4371 := by decide +kernel

private theorem ok_root_9_3_0_b11_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.r.l.v).add T3_9.l.r.v).add T4_3.r.l.v).add T5_0.r.l.v) T1_1.l.l T2_4.r.l T3_9.l.r T4_3.r.l T5_0.r.l suffix4371 = some suffix4376 := by decide +kernel

private theorem ok_root_9_3_0_b11_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.r.l.v).add T3_9.l.r.v).add T4_3.r.l.v).add T5_0.r.r.v) T1_1.l.l T2_4.r.l T3_9.l.r T4_3.r.l T5_0.r.r suffix4376 = some suffix4377 := by decide +kernel

private theorem ok_root_9_3_0_b11_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.r.l.v).add T3_9.l.r.v).add T4_3.r.r.v).add T5_0.r.l.v) T1_1.l.l T2_4.r.l T3_9.l.r T4_3.r.r T5_0.r.l suffix4377 = some suffix4401 := by decide +kernel

private theorem ok_root_9_3_0_b11_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.r.l.v).add T3_9.l.r.v).add T4_3.r.r.v).add T5_0.r.r.v) T1_1.l.l T2_4.r.l T3_9.l.r T4_3.r.r T5_0.r.r suffix4401 = some suffix4434 := by decide +kernel

private theorem ok_root_9_3_0_b11_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.r.r.v).add T3_9.l.l.v).add T4_3.r.l.v).add T5_0.r.l.v) T1_1.l.l T2_4.r.r T3_9.l.l T4_3.r.l T5_0.r.l suffix4434 = some suffix4434 := by decide +kernel

private theorem ok_root_9_3_0_b11_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.r.r.v).add T3_9.l.l.v).add T4_3.r.l.v).add T5_0.r.r.v) T1_1.l.l T2_4.r.r T3_9.l.l T4_3.r.l T5_0.r.r suffix4434 = some suffix4435 := by decide +kernel

private theorem ok_root_9_3_0_b11_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.r.r.v).add T3_9.l.l.v).add T4_3.r.r.v).add T5_0.r.l.v) T1_1.l.l T2_4.r.r T3_9.l.l T4_3.r.r T5_0.r.l suffix4435 = some suffix4436 := by decide +kernel

private theorem ok_root_9_3_0_b11_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.r.r.v).add T3_9.l.l.v).add T4_3.r.r.v).add T5_0.r.r.v) T1_1.l.l T2_4.r.r T3_9.l.l T4_3.r.r T5_0.r.r suffix4436 = some suffix4437 := by decide +kernel

private theorem ok_root_9_3_0_b11_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.r.r.v).add T3_9.l.r.v).add T4_3.r.l.v).add T5_0.r.l.v) T1_1.l.l T2_4.r.r T3_9.l.r T4_3.r.l T5_0.r.l suffix4437 = some suffix4437 := by decide +kernel

private theorem ok_root_9_3_0_b11_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.r.r.v).add T3_9.l.r.v).add T4_3.r.l.v).add T5_0.r.r.v) T1_1.l.l T2_4.r.r T3_9.l.r T4_3.r.l T5_0.r.r suffix4437 = some suffix4438 := by decide +kernel

private theorem ok_root_9_3_0_b11_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.r.r.v).add T3_9.l.r.v).add T4_3.r.r.v).add T5_0.r.l.v) T1_1.l.l T2_4.r.r T3_9.l.r T4_3.r.r T5_0.r.l suffix4438 = some suffix4439 := by decide +kernel

private theorem ok_root_9_3_0_b11_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.r.r.v).add T3_9.l.r.v).add T4_3.r.r.v).add T5_0.r.r.v) T1_1.l.l T2_4.r.r T3_9.l.r T4_3.r.r T5_0.r.r suffix4439 = some suffix4440 := by decide +kernel

private theorem ok_root_9_3_0_b11_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.r.l.v).add T3_9.l.l.v).add T4_3.r.l.v).add T5_0.r.l.v) T1_1.l.r T2_4.r.l T3_9.l.l T4_3.r.l T5_0.r.l suffix4440 = some suffix4459 := by decide +kernel

private theorem ok_root_9_3_0_b11_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.r.l.v).add T3_9.l.l.v).add T4_3.r.l.v).add T5_0.r.r.v) T1_1.l.r T2_4.r.l T3_9.l.l T4_3.r.l T5_0.r.r suffix4459 = some suffix4484 := by decide +kernel

private theorem ok_root_9_3_0_b11_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.r.l.v).add T3_9.l.l.v).add T4_3.r.r.v).add T5_0.r.l.v) T1_1.l.r T2_4.r.l T3_9.l.l T4_3.r.r T5_0.r.l suffix4484 = some suffix4511 := by decide +kernel

private theorem ok_root_9_3_0_b11_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.r.l.v).add T3_9.l.l.v).add T4_3.r.r.v).add T5_0.r.r.v) T1_1.l.r T2_4.r.l T3_9.l.l T4_3.r.r T5_0.r.r suffix4511 = some suffix4544 := by decide +kernel

private theorem ok_root_9_3_0_b11_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.r.l.v).add T3_9.l.r.v).add T4_3.r.l.v).add T5_0.r.l.v) T1_1.l.r T2_4.r.l T3_9.l.r T4_3.r.l T5_0.r.l suffix4544 = some suffix4554 := by decide +kernel

private theorem ok_root_9_3_0_b11_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.r.l.v).add T3_9.l.r.v).add T4_3.r.l.v).add T5_0.r.r.v) T1_1.l.r T2_4.r.l T3_9.l.r T4_3.r.l T5_0.r.r suffix4554 = some suffix4571 := by decide +kernel

private theorem ok_root_9_3_0_b11_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.r.l.v).add T3_9.l.r.v).add T4_3.r.r.v).add T5_0.r.l.v) T1_1.l.r T2_4.r.l T3_9.l.r T4_3.r.r T5_0.r.l suffix4571 = some suffix4600 := by decide +kernel

private theorem ok_root_9_3_0_b11_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.r.l.v).add T3_9.l.r.v).add T4_3.r.r.v).add T5_0.r.r.v) T1_1.l.r T2_4.r.l T3_9.l.r T4_3.r.r T5_0.r.r suffix4600 = some suffix4633 := by decide +kernel

private theorem ok_root_9_3_0_b11_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.r.r.v).add T3_9.l.l.v).add T4_3.r.l.v).add T5_0.r.l.v) T1_1.l.r T2_4.r.r T3_9.l.l T4_3.r.l T5_0.r.l suffix4633 = some suffix4634 := by decide +kernel

private theorem ok_root_9_3_0_b11_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.r.r.v).add T3_9.l.l.v).add T4_3.r.l.v).add T5_0.r.r.v) T1_1.l.r T2_4.r.r T3_9.l.l T4_3.r.l T5_0.r.r suffix4634 = some suffix4635 := by decide +kernel

private theorem ok_root_9_3_0_b11_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.r.r.v).add T3_9.l.l.v).add T4_3.r.r.v).add T5_0.r.l.v) T1_1.l.r T2_4.r.r T3_9.l.l T4_3.r.r T5_0.r.l suffix4635 = some suffix4636 := by decide +kernel

private theorem ok_root_9_3_0_b11_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.r.r.v).add T3_9.l.l.v).add T4_3.r.r.v).add T5_0.r.r.v) T1_1.l.r T2_4.r.r T3_9.l.l T4_3.r.r T5_0.r.r suffix4636 = some suffix4637 := by decide +kernel

private theorem ok_root_9_3_0_b11_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.r.r.v).add T3_9.l.r.v).add T4_3.r.l.v).add T5_0.r.l.v) T1_1.l.r T2_4.r.r T3_9.l.r T4_3.r.l T5_0.r.l suffix4637 = some suffix4638 := by decide +kernel

private theorem ok_root_9_3_0_b11_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.r.r.v).add T3_9.l.r.v).add T4_3.r.l.v).add T5_0.r.r.v) T1_1.l.r T2_4.r.r T3_9.l.r T4_3.r.l T5_0.r.r suffix4638 = some suffix4639 := by decide +kernel

private theorem ok_root_9_3_0_b11_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.r.r.v).add T3_9.l.r.v).add T4_3.r.r.v).add T5_0.r.l.v) T1_1.l.r T2_4.r.r T3_9.l.r T4_3.r.r T5_0.r.l suffix4639 = some suffix4640 := by decide +kernel

private theorem ok_root_9_3_0_b11_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.r.r.v).add T3_9.l.r.v).add T4_3.r.r.v).add T5_0.r.r.v) T1_1.l.r T2_4.r.r T3_9.l.r T4_3.r.r T5_0.r.r suffix4640 = some suffix4641 := by decide +kernel

private theorem ok_root_9_3_0_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_4.r.v).add T3_9.l.v).add T4_3.r.v).add T5_0.r.v) T1_1.l T2_4.r T3_9.l T4_3.r T5_0.r suffix4299 = some suffix4641 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_1.l T2_4.r T3_9.l T4_3.r T5_0.r suffix4300 = some suffix4641
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4440)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4434)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4371)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4315)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4314)
            · exact ok_root_9_3_0_b11_b0
            · exact ok_root_9_3_0_b11_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4338)
            · exact ok_root_9_3_0_b11_b2
            · exact ok_root_9_3_0_b11_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4377)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4376)
            · exact ok_root_9_3_0_b11_b4
            · exact ok_root_9_3_0_b11_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4401)
            · exact ok_root_9_3_0_b11_b6
            · exact ok_root_9_3_0_b11_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4437)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4435)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4434)
            · exact ok_root_9_3_0_b11_b8
            · exact ok_root_9_3_0_b11_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4436)
            · exact ok_root_9_3_0_b11_b10
            · exact ok_root_9_3_0_b11_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4438)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4437)
            · exact ok_root_9_3_0_b11_b12
            · exact ok_root_9_3_0_b11_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4439)
            · exact ok_root_9_3_0_b11_b14
            · exact ok_root_9_3_0_b11_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4633)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4544)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4484)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4459)
            · exact ok_root_9_3_0_b11_b16
            · exact ok_root_9_3_0_b11_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4511)
            · exact ok_root_9_3_0_b11_b18
            · exact ok_root_9_3_0_b11_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4571)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4554)
            · exact ok_root_9_3_0_b11_b20
            · exact ok_root_9_3_0_b11_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4600)
            · exact ok_root_9_3_0_b11_b22
            · exact ok_root_9_3_0_b11_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4637)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4635)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4634)
            · exact ok_root_9_3_0_b11_b24
            · exact ok_root_9_3_0_b11_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4636)
            · exact ok_root_9_3_0_b11_b26
            · exact ok_root_9_3_0_b11_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4639)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4638)
            · exact ok_root_9_3_0_b11_b28
            · exact ok_root_9_3_0_b11_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4640)
            · exact ok_root_9_3_0_b11_b30
            · exact ok_root_9_3_0_b11_b31

private theorem ok_root_9_3_0_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_4.r.v).add T3_9.r.v).add T4_3.l.v).add T5_0.l.v) T1_1.l T2_4.r T3_9.r T4_3.l T5_0.l suffix4641 = some suffix4641 := by decide +kernel

private theorem ok_root_9_3_0_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_4.r.v).add T3_9.r.v).add T4_3.l.v).add T5_0.r.v) T1_1.l T2_4.r T3_9.r T4_3.l T5_0.r suffix4641 = some suffix4642 := by decide +kernel

private theorem ok_root_9_3_0_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_4.r.v).add T3_9.r.v).add T4_3.r.v).add T5_0.l.v) T1_1.l T2_4.r T3_9.r T4_3.r T5_0.l suffix4642 = some suffix4643 := by decide +kernel

private theorem ok_root_9_3_0_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_4.r.v).add T3_9.r.v).add T4_3.r.v).add T5_0.r.v) T1_1.l T2_4.r T3_9.r T4_3.r T5_0.r suffix4643 = some suffix4691 := by decide +kernel

private theorem ok_root_9_3_0_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_4.l.v).add T3_9.l.v).add T4_3.l.v).add T5_0.l.v) T1_1.r T2_4.l T3_9.l T4_3.l T5_0.l suffix4691 = some suffix4693 := by decide +kernel

private theorem ok_root_9_3_0_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_4.l.v).add T3_9.l.v).add T4_3.l.v).add T5_0.r.v) T1_1.r T2_4.l T3_9.l T4_3.l T5_0.r suffix4693 = some suffix4698 := by decide +kernel

private theorem ok_root_9_3_0_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_4.l.v).add T3_9.l.v).add T4_3.r.v).add T5_0.l.v) T1_1.r T2_4.l T3_9.l T4_3.r T5_0.l suffix4698 = some suffix4704 := by decide +kernel

private theorem ok_root_9_3_0_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_4.l.v).add T3_9.l.v).add T4_3.r.v).add T5_0.r.v) T1_1.r T2_4.l T3_9.l T4_3.r T5_0.r suffix4704 = some suffix4846 := by decide +kernel

private theorem ok_root_9_3_0_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_4.l.v).add T3_9.r.v).add T4_3.l.v).add T5_0.l.v) T1_1.r T2_4.l T3_9.r T4_3.l T5_0.l suffix4846 = some suffix4846 := by decide +kernel

private theorem ok_root_9_3_0_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_4.l.v).add T3_9.r.v).add T4_3.l.v).add T5_0.r.v) T1_1.r T2_4.l T3_9.r T4_3.l T5_0.r suffix4846 = some suffix4846 := by decide +kernel

private theorem ok_root_9_3_0_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_4.l.v).add T3_9.r.v).add T4_3.r.v).add T5_0.l.v) T1_1.r T2_4.l T3_9.r T4_3.r T5_0.l suffix4846 = some suffix4846 := by decide +kernel

private theorem ok_root_9_3_0_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_4.l.v).add T3_9.r.v).add T4_3.r.v).add T5_0.r.v) T1_1.r T2_4.l T3_9.r T4_3.r T5_0.r suffix4846 = some suffix4848 := by decide +kernel

private theorem ok_root_9_3_0_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_4.r.v).add T3_9.l.v).add T4_3.l.v).add T5_0.l.v) T1_1.r T2_4.r T3_9.l T4_3.l T5_0.l suffix4848 = some suffix4849 := by decide +kernel

private theorem ok_root_9_3_0_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_4.r.v).add T3_9.l.v).add T4_3.l.v).add T5_0.r.v) T1_1.r T2_4.r T3_9.l T4_3.l T5_0.r suffix4849 = some suffix4852 := by decide +kernel

private theorem ok_root_9_3_0_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_4.r.v).add T3_9.l.v).add T4_3.r.v).add T5_0.l.v) T1_1.r T2_4.r T3_9.l T4_3.r T5_0.l suffix4852 = some suffix4856 := by decide +kernel

private theorem ok_root_9_3_0_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_4.r.v).add T3_9.l.v).add T4_3.r.v).add T5_0.r.v) T1_1.r T2_4.r T3_9.l T4_3.r T5_0.r suffix4856 = some suffix4978 := by decide +kernel

private theorem ok_root_9_3_0_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_4.r.v).add T3_9.r.v).add T4_3.l.v).add T5_0.l.v) T1_1.r T2_4.r T3_9.r T4_3.l T5_0.l suffix4978 = some suffix4978 := by decide +kernel

private theorem ok_root_9_3_0_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_4.r.v).add T3_9.r.v).add T4_3.l.v).add T5_0.r.v) T1_1.r T2_4.r T3_9.r T4_3.l T5_0.r suffix4978 = some suffix4979 := by decide +kernel

private theorem ok_root_9_3_0_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_4.r.v).add T3_9.r.v).add T4_3.r.v).add T5_0.l.v) T1_1.r T2_4.r T3_9.r T4_3.r T5_0.l suffix4979 = some suffix4980 := by decide +kernel

private theorem ok_root_9_3_0_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_4.r.v).add T3_9.r.v).add T4_3.r.v).add T5_0.r.v) T1_1.r T2_4.r T3_9.r T4_3.r T5_0.r suffix4980 = some suffix5000 := by decide +kernel

private theorem ok_root_9_3_0 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_1.v).add T2_4.v).add T3_9.v).add T4_3.v).add T5_0.v) T1_1 T2_4 T3_9 T4_3 T5_0 suffix3043 = some suffix5000 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_1 T2_4 T3_9 T4_3 T5_0 suffix3044 = some suffix5000
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4691)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4278)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4230)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3181)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3057)
            · exact ok_root_9_3_0_b0
            · exact ok_root_9_3_0_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3331)
            · exact ok_root_9_3_0_b2
            · exact ok_root_9_3_0_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4231)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4230)
            · exact ok_root_9_3_0_b4
            · exact ok_root_9_3_0_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4235)
            · exact ok_root_9_3_0_b6
            · exact ok_root_9_3_0_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4641)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4290)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4281)
            · exact ok_root_9_3_0_b8
            · exact ok_root_9_3_0_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4299)
            · exact ok_root_9_3_0_b10
            · exact ok_root_9_3_0_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4642)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4641)
            · exact ok_root_9_3_0_b12
            · exact ok_root_9_3_0_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4643)
            · exact ok_root_9_3_0_b14
            · exact ok_root_9_3_0_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4848)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4846)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4698)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4693)
            · exact ok_root_9_3_0_b16
            · exact ok_root_9_3_0_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4704)
            · exact ok_root_9_3_0_b18
            · exact ok_root_9_3_0_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4846)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4846)
            · exact ok_root_9_3_0_b20
            · exact ok_root_9_3_0_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4846)
            · exact ok_root_9_3_0_b22
            · exact ok_root_9_3_0_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4978)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4852)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4849)
            · exact ok_root_9_3_0_b24
            · exact ok_root_9_3_0_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4856)
            · exact ok_root_9_3_0_b26
            · exact ok_root_9_3_0_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4979)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4978)
            · exact ok_root_9_3_0_b28
            · exact ok_root_9_3_0_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4980)
            · exact ok_root_9_3_0_b30
            · exact ok_root_9_3_0_b31

private theorem ok_root_9_3_1_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_4.l.v).add T3_9.l.v).add T4_3.l.v).add T5_1.l.v) T1_1.l T2_4.l T3_9.l T4_3.l T5_1.l suffix5001 = some suffix5006 := by decide +kernel

private theorem ok_root_9_3_1_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_4.l.v).add T3_9.l.v).add T4_3.l.v).add T5_1.r.v) T1_1.l T2_4.l T3_9.l T4_3.l T5_1.r suffix5006 = some suffix5006 := by decide +kernel

private theorem ok_root_9_3_1_b2_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.l.l.v).add T3_9.l.l.v).add T4_3.r.l.v).add T5_1.l.l.v) T1_1.l.l T2_4.l.l T3_9.l.l T4_3.r.l T5_1.l.l suffix5007 = some suffix5040 := by decide +kernel

private theorem ok_root_9_3_1_b2_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.l.l.v).add T3_9.l.l.v).add T4_3.r.l.v).add T5_1.l.r.v) T1_1.l.l T2_4.l.l T3_9.l.l T4_3.r.l T5_1.l.r suffix5040 = some suffix5041 := by decide +kernel

private theorem ok_root_9_3_1_b2_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.l.l.v).add T3_9.l.l.v).add T4_3.r.r.v).add T5_1.l.l.v) T1_1.l.l T2_4.l.l T3_9.l.l T4_3.r.r T5_1.l.l suffix5041 = some suffix5074 := by decide +kernel

private theorem ok_root_9_3_1_b2_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.l.l.v).add T3_9.l.l.v).add T4_3.r.r.v).add T5_1.l.r.v) T1_1.l.l T2_4.l.l T3_9.l.l T4_3.r.r T5_1.l.r suffix5074 = some suffix5075 := by decide +kernel

private theorem ok_root_9_3_1_b2_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.l.l.v).add T3_9.l.r.v).add T4_3.r.l.v).add T5_1.l.l.v) T1_1.l.l T2_4.l.l T3_9.l.r T4_3.r.l T5_1.l.l suffix5075 = some suffix5076 := by decide +kernel

private theorem ok_root_9_3_1_b2_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.l.l.v).add T3_9.l.r.v).add T4_3.r.l.v).add T5_1.l.r.v) T1_1.l.l T2_4.l.l T3_9.l.r T4_3.r.l T5_1.l.r suffix5076 = some suffix5077 := by decide +kernel

private theorem ok_root_9_3_1_b2_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.l.l.v).add T3_9.l.r.v).add T4_3.r.r.v).add T5_1.l.l.v) T1_1.l.l T2_4.l.l T3_9.l.r T4_3.r.r T5_1.l.l suffix5077 = some suffix5110 := by decide +kernel

private theorem ok_root_9_3_1_b2_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.l.l.v).add T3_9.l.r.v).add T4_3.r.r.v).add T5_1.l.r.v) T1_1.l.l T2_4.l.l T3_9.l.r T4_3.r.r T5_1.l.r suffix5110 = some suffix5111 := by decide +kernel

private theorem ok_root_9_3_1_b2_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.l.r.v).add T3_9.l.l.v).add T4_3.r.l.v).add T5_1.l.l.v) T1_1.l.l T2_4.l.r T3_9.l.l T4_3.r.l T5_1.l.l suffix5111 = some suffix5140 := by decide +kernel

private theorem ok_root_9_3_1_b2_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.l.r.v).add T3_9.l.l.v).add T4_3.r.l.v).add T5_1.l.r.v) T1_1.l.l T2_4.l.r T3_9.l.l T4_3.r.l T5_1.l.r suffix5140 = some suffix5141 := by decide +kernel

private theorem ok_root_9_3_1_b2_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.l.r.v).add T3_9.l.l.v).add T4_3.r.r.v).add T5_1.l.l.v) T1_1.l.l T2_4.l.r T3_9.l.l T4_3.r.r T5_1.l.l suffix5141 = some suffix5174 := by decide +kernel

private theorem ok_root_9_3_1_b2_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.l.r.v).add T3_9.l.l.v).add T4_3.r.r.v).add T5_1.l.r.v) T1_1.l.l T2_4.l.r T3_9.l.l T4_3.r.r T5_1.l.r suffix5174 = some suffix5175 := by decide +kernel

private theorem ok_root_9_3_1_b2_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.l.r.v).add T3_9.l.r.v).add T4_3.r.l.v).add T5_1.l.l.v) T1_1.l.l T2_4.l.r T3_9.l.r T4_3.r.l T5_1.l.l suffix5175 = some suffix5176 := by decide +kernel

private theorem ok_root_9_3_1_b2_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.l.r.v).add T3_9.l.r.v).add T4_3.r.l.v).add T5_1.l.r.v) T1_1.l.l T2_4.l.r T3_9.l.r T4_3.r.l T5_1.l.r suffix5176 = some suffix5177 := by decide +kernel

private theorem ok_root_9_3_1_b2_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.l.r.v).add T3_9.l.r.v).add T4_3.r.r.v).add T5_1.l.l.v) T1_1.l.l T2_4.l.r T3_9.l.r T4_3.r.r T5_1.l.l suffix5177 = some suffix5210 := by decide +kernel

private theorem ok_root_9_3_1_b2_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.l.r.v).add T3_9.l.r.v).add T4_3.r.r.v).add T5_1.l.r.v) T1_1.l.l T2_4.l.r T3_9.l.r T4_3.r.r T5_1.l.r suffix5210 = some suffix5211 := by decide +kernel

private theorem ok_root_9_3_1_b2_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.l.l.v).add T3_9.l.l.v).add T4_3.r.l.v).add T5_1.l.l.v) T1_1.l.r T2_4.l.l T3_9.l.l T4_3.r.l T5_1.l.l suffix5211 = some suffix5212 := by decide +kernel

private theorem ok_root_9_3_1_b2_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.l.l.v).add T3_9.l.l.v).add T4_3.r.l.v).add T5_1.l.r.v) T1_1.l.r T2_4.l.l T3_9.l.l T4_3.r.l T5_1.l.r suffix5212 = some suffix5213 := by decide +kernel

private theorem ok_root_9_3_1_b2_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.l.l.v).add T3_9.l.l.v).add T4_3.r.r.v).add T5_1.l.l.v) T1_1.l.r T2_4.l.l T3_9.l.l T4_3.r.r T5_1.l.l suffix5213 = some suffix5246 := by decide +kernel

private theorem ok_root_9_3_1_b2_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.l.l.v).add T3_9.l.l.v).add T4_3.r.r.v).add T5_1.l.r.v) T1_1.l.r T2_4.l.l T3_9.l.l T4_3.r.r T5_1.l.r suffix5246 = some suffix5247 := by decide +kernel

private theorem ok_root_9_3_1_b2_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.l.l.v).add T3_9.l.r.v).add T4_3.r.l.v).add T5_1.l.l.v) T1_1.l.r T2_4.l.l T3_9.l.r T4_3.r.l T5_1.l.l suffix5247 = some suffix5248 := by decide +kernel

private theorem ok_root_9_3_1_b2_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.l.l.v).add T3_9.l.r.v).add T4_3.r.l.v).add T5_1.l.r.v) T1_1.l.r T2_4.l.l T3_9.l.r T4_3.r.l T5_1.l.r suffix5248 = some suffix5248 := by decide +kernel

private theorem ok_root_9_3_1_b2_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.l.l.v).add T3_9.l.r.v).add T4_3.r.r.v).add T5_1.l.l.v) T1_1.l.r T2_4.l.l T3_9.l.r T4_3.r.r T5_1.l.l suffix5248 = some suffix5279 := by decide +kernel

private theorem ok_root_9_3_1_b2_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.l.l.v).add T3_9.l.r.v).add T4_3.r.r.v).add T5_1.l.r.v) T1_1.l.r T2_4.l.l T3_9.l.r T4_3.r.r T5_1.l.r suffix5279 = some suffix5280 := by decide +kernel

private theorem ok_root_9_3_1_b2_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.l.r.v).add T3_9.l.l.v).add T4_3.r.l.v).add T5_1.l.l.v) T1_1.l.r T2_4.l.r T3_9.l.l T4_3.r.l T5_1.l.l suffix5280 = some suffix5281 := by decide +kernel

private theorem ok_root_9_3_1_b2_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.l.r.v).add T3_9.l.l.v).add T4_3.r.l.v).add T5_1.l.r.v) T1_1.l.r T2_4.l.r T3_9.l.l T4_3.r.l T5_1.l.r suffix5281 = some suffix5282 := by decide +kernel

private theorem ok_root_9_3_1_b2_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.l.r.v).add T3_9.l.l.v).add T4_3.r.r.v).add T5_1.l.l.v) T1_1.l.r T2_4.l.r T3_9.l.l T4_3.r.r T5_1.l.l suffix5282 = some suffix5315 := by decide +kernel

private theorem ok_root_9_3_1_b2_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.l.r.v).add T3_9.l.l.v).add T4_3.r.r.v).add T5_1.l.r.v) T1_1.l.r T2_4.l.r T3_9.l.l T4_3.r.r T5_1.l.r suffix5315 = some suffix5316 := by decide +kernel

private theorem ok_root_9_3_1_b2_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.l.r.v).add T3_9.l.r.v).add T4_3.r.l.v).add T5_1.l.l.v) T1_1.l.r T2_4.l.r T3_9.l.r T4_3.r.l T5_1.l.l suffix5316 = some suffix5317 := by decide +kernel

private theorem ok_root_9_3_1_b2_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.l.r.v).add T3_9.l.r.v).add T4_3.r.l.v).add T5_1.l.r.v) T1_1.l.r T2_4.l.r T3_9.l.r T4_3.r.l T5_1.l.r suffix5317 = some suffix5318 := by decide +kernel

private theorem ok_root_9_3_1_b2_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.l.r.v).add T3_9.l.r.v).add T4_3.r.r.v).add T5_1.l.l.v) T1_1.l.r T2_4.l.r T3_9.l.r T4_3.r.r T5_1.l.l suffix5318 = some suffix5351 := by decide +kernel

private theorem ok_root_9_3_1_b2_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.l.r.v).add T3_9.l.r.v).add T4_3.r.r.v).add T5_1.l.r.v) T1_1.l.r T2_4.l.r T3_9.l.r T4_3.r.r T5_1.l.r suffix5351 = some suffix5352 := by decide +kernel

private theorem ok_root_9_3_1_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_4.l.v).add T3_9.l.v).add T4_3.r.v).add T5_1.l.v) T1_1.l T2_4.l T3_9.l T4_3.r T5_1.l suffix5006 = some suffix5352 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_1.l T2_4.l T3_9.l T4_3.r T5_1.l suffix5007 = some suffix5352
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5211)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5111)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5075)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5041)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5040)
            · exact ok_root_9_3_1_b2_b0
            · exact ok_root_9_3_1_b2_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5074)
            · exact ok_root_9_3_1_b2_b2
            · exact ok_root_9_3_1_b2_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5077)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5076)
            · exact ok_root_9_3_1_b2_b4
            · exact ok_root_9_3_1_b2_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5110)
            · exact ok_root_9_3_1_b2_b6
            · exact ok_root_9_3_1_b2_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5175)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5141)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5140)
            · exact ok_root_9_3_1_b2_b8
            · exact ok_root_9_3_1_b2_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5174)
            · exact ok_root_9_3_1_b2_b10
            · exact ok_root_9_3_1_b2_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5177)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5176)
            · exact ok_root_9_3_1_b2_b12
            · exact ok_root_9_3_1_b2_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5210)
            · exact ok_root_9_3_1_b2_b14
            · exact ok_root_9_3_1_b2_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5280)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5247)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5213)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5212)
            · exact ok_root_9_3_1_b2_b16
            · exact ok_root_9_3_1_b2_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5246)
            · exact ok_root_9_3_1_b2_b18
            · exact ok_root_9_3_1_b2_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5248)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5248)
            · exact ok_root_9_3_1_b2_b20
            · exact ok_root_9_3_1_b2_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5279)
            · exact ok_root_9_3_1_b2_b22
            · exact ok_root_9_3_1_b2_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5316)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5282)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5281)
            · exact ok_root_9_3_1_b2_b24
            · exact ok_root_9_3_1_b2_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5315)
            · exact ok_root_9_3_1_b2_b26
            · exact ok_root_9_3_1_b2_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5318)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5317)
            · exact ok_root_9_3_1_b2_b28
            · exact ok_root_9_3_1_b2_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5351)
            · exact ok_root_9_3_1_b2_b30
            · exact ok_root_9_3_1_b2_b31

private theorem ok_root_9_3_1_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_4.l.v).add T3_9.l.v).add T4_3.r.v).add T5_1.r.v) T1_1.l T2_4.l T3_9.l T4_3.r T5_1.r suffix5352 = some suffix5353 := by decide +kernel

private theorem ok_root_9_3_1_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_4.l.v).add T3_9.r.v).add T4_3.l.v).add T5_1.l.v) T1_1.l T2_4.l T3_9.r T4_3.l T5_1.l suffix5353 = some suffix5353 := by decide +kernel

private theorem ok_root_9_3_1_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_4.l.v).add T3_9.r.v).add T4_3.l.v).add T5_1.r.v) T1_1.l T2_4.l T3_9.r T4_3.l T5_1.r suffix5353 = some suffix5353 := by decide +kernel

private theorem ok_root_9_3_1_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_4.l.v).add T3_9.r.v).add T4_3.r.v).add T5_1.l.v) T1_1.l T2_4.l T3_9.r T4_3.r T5_1.l suffix5353 = some suffix5366 := by decide +kernel

private theorem ok_root_9_3_1_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_4.l.v).add T3_9.r.v).add T4_3.r.v).add T5_1.r.v) T1_1.l T2_4.l T3_9.r T4_3.r T5_1.r suffix5366 = some suffix5367 := by decide +kernel

private theorem ok_root_9_3_1_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_4.r.v).add T3_9.l.v).add T4_3.l.v).add T5_1.l.v) T1_1.l T2_4.r T3_9.l T4_3.l T5_1.l suffix5367 = some suffix5368 := by decide +kernel

private theorem ok_root_9_3_1_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_4.r.v).add T3_9.l.v).add T4_3.l.v).add T5_1.r.v) T1_1.l T2_4.r T3_9.l T4_3.l T5_1.r suffix5368 = some suffix5368 := by decide +kernel

private theorem ok_root_9_3_1_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_4.r.v).add T3_9.l.v).add T4_3.r.v).add T5_1.l.v) T1_1.l T2_4.r T3_9.l T4_3.r T5_1.l suffix5368 = some suffix5483 := by decide +kernel

private theorem ok_root_9_3_1_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_4.r.v).add T3_9.l.v).add T4_3.r.v).add T5_1.r.v) T1_1.l T2_4.r T3_9.l T4_3.r T5_1.r suffix5483 = some suffix5484 := by decide +kernel

private theorem ok_root_9_3_1_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_4.r.v).add T3_9.r.v).add T4_3.l.v).add T5_1.l.v) T1_1.l T2_4.r T3_9.r T4_3.l T5_1.l suffix5484 = some suffix5485 := by decide +kernel

private theorem ok_root_9_3_1_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_4.r.v).add T3_9.r.v).add T4_3.l.v).add T5_1.r.v) T1_1.l T2_4.r T3_9.r T4_3.l T5_1.r suffix5485 = some suffix5485 := by decide +kernel

private theorem ok_root_9_3_1_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_4.r.v).add T3_9.r.v).add T4_3.r.v).add T5_1.l.v) T1_1.l T2_4.r T3_9.r T4_3.r T5_1.l suffix5485 = some suffix5498 := by decide +kernel

private theorem ok_root_9_3_1_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_4.r.v).add T3_9.r.v).add T4_3.r.v).add T5_1.r.v) T1_1.l T2_4.r T3_9.r T4_3.r T5_1.r suffix5498 = some suffix5499 := by decide +kernel

private theorem ok_root_9_3_1_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_4.l.v).add T3_9.l.v).add T4_3.l.v).add T5_1.l.v) T1_1.r T2_4.l T3_9.l T4_3.l T5_1.l suffix5499 = some suffix5500 := by decide +kernel

private theorem ok_root_9_3_1_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_4.l.v).add T3_9.l.v).add T4_3.l.v).add T5_1.r.v) T1_1.r T2_4.l T3_9.l T4_3.l T5_1.r suffix5500 = some suffix5500 := by decide +kernel

private theorem ok_root_9_3_1_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_4.l.v).add T3_9.l.v).add T4_3.r.v).add T5_1.l.v) T1_1.r T2_4.l T3_9.l T4_3.r T5_1.l suffix5500 = some suffix5516 := by decide +kernel

private theorem ok_root_9_3_1_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_4.l.v).add T3_9.l.v).add T4_3.r.v).add T5_1.r.v) T1_1.r T2_4.l T3_9.l T4_3.r T5_1.r suffix5516 = some suffix5517 := by decide +kernel

private theorem ok_root_9_3_1_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_4.l.v).add T3_9.r.v).add T4_3.l.v).add T5_1.l.v) T1_1.r T2_4.l T3_9.r T4_3.l T5_1.l suffix5517 = some suffix5517 := by decide +kernel

private theorem ok_root_9_3_1_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_4.l.v).add T3_9.r.v).add T4_3.l.v).add T5_1.r.v) T1_1.r T2_4.l T3_9.r T4_3.l T5_1.r suffix5517 = some suffix5517 := by decide +kernel

private theorem ok_root_9_3_1_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_4.l.v).add T3_9.r.v).add T4_3.r.v).add T5_1.l.v) T1_1.r T2_4.l T3_9.r T4_3.r T5_1.l suffix5517 = some suffix5520 := by decide +kernel

private theorem ok_root_9_3_1_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_4.l.v).add T3_9.r.v).add T4_3.r.v).add T5_1.r.v) T1_1.r T2_4.l T3_9.r T4_3.r T5_1.r suffix5520 = some suffix5520 := by decide +kernel

private theorem ok_root_9_3_1_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_4.r.v).add T3_9.l.v).add T4_3.l.v).add T5_1.l.v) T1_1.r T2_4.r T3_9.l T4_3.l T5_1.l suffix5520 = some suffix5521 := by decide +kernel

private theorem ok_root_9_3_1_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_4.r.v).add T3_9.l.v).add T4_3.l.v).add T5_1.r.v) T1_1.r T2_4.r T3_9.l T4_3.l T5_1.r suffix5521 = some suffix5521 := by decide +kernel

private theorem ok_root_9_3_1_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_4.r.v).add T3_9.l.v).add T4_3.r.v).add T5_1.l.v) T1_1.r T2_4.r T3_9.l T4_3.r T5_1.l suffix5521 = some suffix5538 := by decide +kernel

private theorem ok_root_9_3_1_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_4.r.v).add T3_9.l.v).add T4_3.r.v).add T5_1.r.v) T1_1.r T2_4.r T3_9.l T4_3.r T5_1.r suffix5538 = some suffix5539 := by decide +kernel

private theorem ok_root_9_3_1_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_4.r.v).add T3_9.r.v).add T4_3.l.v).add T5_1.l.v) T1_1.r T2_4.r T3_9.r T4_3.l T5_1.l suffix5539 = some suffix5539 := by decide +kernel

private theorem ok_root_9_3_1_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_4.r.v).add T3_9.r.v).add T4_3.l.v).add T5_1.r.v) T1_1.r T2_4.r T3_9.r T4_3.l T5_1.r suffix5539 = some suffix5539 := by decide +kernel

private theorem ok_root_9_3_1_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_4.r.v).add T3_9.r.v).add T4_3.r.v).add T5_1.l.v) T1_1.r T2_4.r T3_9.r T4_3.r T5_1.l suffix5539 = some suffix5547 := by decide +kernel

private theorem ok_root_9_3_1_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_4.r.v).add T3_9.r.v).add T4_3.r.v).add T5_1.r.v) T1_1.r T2_4.r T3_9.r T4_3.r T5_1.r suffix5547 = some suffix5548 := by decide +kernel

private theorem ok_root_9_3_1 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_1.v).add T2_4.v).add T3_9.v).add T4_3.v).add T5_1.v) T1_1 T2_4 T3_9 T4_3 T5_1 suffix5000 = some suffix5548 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_1 T2_4 T3_9 T4_3 T5_1 suffix5001 = some suffix5548
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5499)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5367)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5353)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5006)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5006)
            · exact ok_root_9_3_1_b0
            · exact ok_root_9_3_1_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5352)
            · exact ok_root_9_3_1_b2
            · exact ok_root_9_3_1_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5353)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5353)
            · exact ok_root_9_3_1_b4
            · exact ok_root_9_3_1_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5366)
            · exact ok_root_9_3_1_b6
            · exact ok_root_9_3_1_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5484)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5368)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5368)
            · exact ok_root_9_3_1_b8
            · exact ok_root_9_3_1_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5483)
            · exact ok_root_9_3_1_b10
            · exact ok_root_9_3_1_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5485)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5485)
            · exact ok_root_9_3_1_b12
            · exact ok_root_9_3_1_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5498)
            · exact ok_root_9_3_1_b14
            · exact ok_root_9_3_1_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5520)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5517)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5500)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5500)
            · exact ok_root_9_3_1_b16
            · exact ok_root_9_3_1_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5516)
            · exact ok_root_9_3_1_b18
            · exact ok_root_9_3_1_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5517)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5517)
            · exact ok_root_9_3_1_b20
            · exact ok_root_9_3_1_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5520)
            · exact ok_root_9_3_1_b22
            · exact ok_root_9_3_1_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5539)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5521)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5521)
            · exact ok_root_9_3_1_b24
            · exact ok_root_9_3_1_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5538)
            · exact ok_root_9_3_1_b26
            · exact ok_root_9_3_1_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5539)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5539)
            · exact ok_root_9_3_1_b28
            · exact ok_root_9_3_1_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5547)
            · exact ok_root_9_3_1_b30
            · exact ok_root_9_3_1_b31

private theorem ok_root_9_3_2 : run_root_9_3 T5_2 suffix5548 = some suffix5549 := by decide +kernel

private theorem ok_root_9_3_3 : run_root_9_3 T5_3 suffix5549 = some suffix5549 := by decide +kernel

private theorem ok_root_9_3_4 : run_root_9_3 T5_4 suffix5549 = some suffix5549 := by decide +kernel

private theorem ok_root_9_3_5 : run_root_9_3 T5_5 suffix5549 = some suffix5549 := by decide +kernel

private theorem ok_root_9_3_6 : run_root_9_3 T5_6 suffix5549 = some suffix5549 := by decide +kernel

private theorem ok_root_9_3_7 : run_root_9_3 T5_7 suffix5549 = some suffix5549 := by decide +kernel

private theorem ok_root_9_3_8 : run_root_9_3 T5_8 suffix5549 = some suffix5549 := by decide +kernel

private theorem ok_root_9_3_9 : run_root_9_3 T5_9 suffix5549 = some suffix5549 := by decide +kernel

private theorem ok_root_9_3_10 : run_root_9_3 T5_10 suffix5549 = some suffix5549 := by decide +kernel

private theorem ok_root_9_3_11 : run_root_9_3 T5_11 suffix5549 = some suffix5552 := by decide +kernel

private theorem ok_root_9_3 : run_root_9 T4_3 suffix3043 = some suffix5552 := by
  have h12 : allH [] run_root_9_3 suffix5552 = some suffix5552 := rfl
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
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_1.v).add T2_4.v).add T3_9.v).add T4_4.v).add v.v) T1_1 T2_4 T3_9 T4_4 v

private theorem ok_root_9_4_0_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_4.l.v).add T3_9.l.v).add T4_4.l.v).add T5_0.l.v) T1_1.l T2_4.l T3_9.l T4_4.l T5_0.l suffix5553 = some suffix5566 := by decide +kernel

private theorem ok_root_9_4_0_b1_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.l.l.v).add T3_9.l.l.v).add T4_4.l.l.v).add T5_0.r.l.v) T1_1.l.l T2_4.l.l T3_9.l.l T4_4.l.l T5_0.r.l suffix5567 = some suffix5600 := by decide +kernel

private theorem ok_root_9_4_0_b1_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.l.l.v).add T3_9.l.l.v).add T4_4.l.l.v).add T5_0.r.r.v) T1_1.l.l T2_4.l.l T3_9.l.l T4_4.l.l T5_0.r.r suffix5600 = some suffix5633 := by decide +kernel

private theorem ok_root_9_4_0_b1_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.l.l.v).add T3_9.l.l.v).add T4_4.l.r.v).add T5_0.r.l.v) T1_1.l.l T2_4.l.l T3_9.l.l T4_4.l.r T5_0.r.l suffix5633 = some suffix5634 := by decide +kernel

private theorem ok_root_9_4_0_b1_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.l.l.v).add T3_9.l.l.v).add T4_4.l.r.v).add T5_0.r.r.v) T1_1.l.l T2_4.l.l T3_9.l.l T4_4.l.r T5_0.r.r suffix5634 = some suffix5667 := by decide +kernel

private theorem ok_root_9_4_0_b1_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.l.l.v).add T3_9.l.r.v).add T4_4.l.l.v).add T5_0.r.l.v) T1_1.l.l T2_4.l.l T3_9.l.r T4_4.l.l T5_0.r.l suffix5667 = some suffix5700 := by decide +kernel

private theorem ok_root_9_4_0_b1_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.l.l.v).add T3_9.l.r.v).add T4_4.l.l.v).add T5_0.r.r.v) T1_1.l.l T2_4.l.l T3_9.l.r T4_4.l.l T5_0.r.r suffix5700 = some suffix5733 := by decide +kernel

private theorem ok_root_9_4_0_b1_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.l.l.v).add T3_9.l.r.v).add T4_4.l.r.v).add T5_0.r.l.v) T1_1.l.l T2_4.l.l T3_9.l.r T4_4.l.r T5_0.r.l suffix5733 = some suffix5734 := by decide +kernel

private theorem ok_root_9_4_0_b1_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.l.l.v).add T3_9.l.r.v).add T4_4.l.r.v).add T5_0.r.r.v) T1_1.l.l T2_4.l.l T3_9.l.r T4_4.l.r T5_0.r.r suffix5734 = some suffix5767 := by decide +kernel

private theorem ok_root_9_4_0_b1_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.l.r.v).add T3_9.l.l.v).add T4_4.l.l.v).add T5_0.r.l.v) T1_1.l.l T2_4.l.r T3_9.l.l T4_4.l.l T5_0.r.l suffix5767 = some suffix5800 := by decide +kernel

private theorem ok_root_9_4_0_b1_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.l.r.v).add T3_9.l.l.v).add T4_4.l.l.v).add T5_0.r.r.v) T1_1.l.l T2_4.l.r T3_9.l.l T4_4.l.l T5_0.r.r suffix5800 = some suffix5833 := by decide +kernel

private theorem ok_root_9_4_0_b1_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.l.r.v).add T3_9.l.l.v).add T4_4.l.r.v).add T5_0.r.l.v) T1_1.l.l T2_4.l.r T3_9.l.l T4_4.l.r T5_0.r.l suffix5833 = some suffix5834 := by decide +kernel

private theorem ok_root_9_4_0_b1_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.l.r.v).add T3_9.l.l.v).add T4_4.l.r.v).add T5_0.r.r.v) T1_1.l.l T2_4.l.r T3_9.l.l T4_4.l.r T5_0.r.r suffix5834 = some suffix5867 := by decide +kernel

private theorem ok_root_9_4_0_b1_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.l.r.v).add T3_9.l.r.v).add T4_4.l.l.v).add T5_0.r.l.v) T1_1.l.l T2_4.l.r T3_9.l.r T4_4.l.l T5_0.r.l suffix5867 = some suffix5900 := by decide +kernel

private theorem ok_root_9_4_0_b1_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.l.r.v).add T3_9.l.r.v).add T4_4.l.l.v).add T5_0.r.r.v) T1_1.l.l T2_4.l.r T3_9.l.r T4_4.l.l T5_0.r.r suffix5900 = some suffix5933 := by decide +kernel

private theorem ok_root_9_4_0_b1_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.l.r.v).add T3_9.l.r.v).add T4_4.l.r.v).add T5_0.r.l.v) T1_1.l.l T2_4.l.r T3_9.l.r T4_4.l.r T5_0.r.l suffix5933 = some suffix5958 := by decide +kernel

private theorem ok_root_9_4_0_b1_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.l.r.v).add T3_9.l.r.v).add T4_4.l.r.v).add T5_0.r.r.v) T1_1.l.l T2_4.l.r T3_9.l.r T4_4.l.r T5_0.r.r suffix5958 = some suffix5991 := by decide +kernel

private theorem ok_root_9_4_0_b1_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.l.l.v).add T3_9.l.l.v).add T4_4.l.l.v).add T5_0.r.l.v) T1_1.l.r T2_4.l.l T3_9.l.l T4_4.l.l T5_0.r.l suffix5991 = some suffix6022 := by decide +kernel

private theorem ok_root_9_4_0_b1_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.l.l.v).add T3_9.l.l.v).add T4_4.l.l.v).add T5_0.r.r.v) T1_1.l.r T2_4.l.l T3_9.l.l T4_4.l.l T5_0.r.r suffix6022 = some suffix6055 := by decide +kernel

private theorem ok_root_9_4_0_b1_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.l.l.v).add T3_9.l.l.v).add T4_4.l.r.v).add T5_0.r.l.v) T1_1.l.r T2_4.l.l T3_9.l.l T4_4.l.r T5_0.r.l suffix6055 = some suffix6056 := by decide +kernel

private theorem ok_root_9_4_0_b1_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.l.l.v).add T3_9.l.l.v).add T4_4.l.r.v).add T5_0.r.r.v) T1_1.l.r T2_4.l.l T3_9.l.l T4_4.l.r T5_0.r.r suffix6056 = some suffix6088 := by decide +kernel

private theorem ok_root_9_4_0_b1_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.l.l.v).add T3_9.l.r.v).add T4_4.l.l.v).add T5_0.r.l.v) T1_1.l.r T2_4.l.l T3_9.l.r T4_4.l.l T5_0.r.l suffix6088 = some suffix6105 := by decide +kernel

private theorem ok_root_9_4_0_b1_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.l.l.v).add T3_9.l.r.v).add T4_4.l.l.v).add T5_0.r.r.v) T1_1.l.r T2_4.l.l T3_9.l.r T4_4.l.l T5_0.r.r suffix6105 = some suffix6136 := by decide +kernel

private theorem ok_root_9_4_0_b1_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.l.l.v).add T3_9.l.r.v).add T4_4.l.r.v).add T5_0.r.l.v) T1_1.l.r T2_4.l.l T3_9.l.r T4_4.l.r T5_0.r.l suffix6136 = some suffix6137 := by decide +kernel

private theorem ok_root_9_4_0_b1_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.l.l.v).add T3_9.l.r.v).add T4_4.l.r.v).add T5_0.r.r.v) T1_1.l.r T2_4.l.l T3_9.l.r T4_4.l.r T5_0.r.r suffix6137 = some suffix6169 := by decide +kernel

private theorem ok_root_9_4_0_b1_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.l.r.v).add T3_9.l.l.v).add T4_4.l.l.v).add T5_0.r.l.v) T1_1.l.r T2_4.l.r T3_9.l.l T4_4.l.l T5_0.r.l suffix6169 = some suffix6201 := by decide +kernel

private theorem ok_root_9_4_0_b1_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.l.r.v).add T3_9.l.l.v).add T4_4.l.l.v).add T5_0.r.r.v) T1_1.l.r T2_4.l.r T3_9.l.l T4_4.l.l T5_0.r.r suffix6201 = some suffix6234 := by decide +kernel

private theorem ok_root_9_4_0_b1_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.l.r.v).add T3_9.l.l.v).add T4_4.l.r.v).add T5_0.r.l.v) T1_1.l.r T2_4.l.r T3_9.l.l T4_4.l.r T5_0.r.l suffix6234 = some suffix6235 := by decide +kernel

private theorem ok_root_9_4_0_b1_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.l.r.v).add T3_9.l.l.v).add T4_4.l.r.v).add T5_0.r.r.v) T1_1.l.r T2_4.l.r T3_9.l.l T4_4.l.r T5_0.r.r suffix6235 = some suffix6267 := by decide +kernel

private theorem ok_root_9_4_0_b1_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.l.r.v).add T3_9.l.r.v).add T4_4.l.l.v).add T5_0.r.l.v) T1_1.l.r T2_4.l.r T3_9.l.r T4_4.l.l T5_0.r.l suffix6267 = some suffix6298 := by decide +kernel

private theorem ok_root_9_4_0_b1_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.l.r.v).add T3_9.l.r.v).add T4_4.l.l.v).add T5_0.r.r.v) T1_1.l.r T2_4.l.r T3_9.l.r T4_4.l.l T5_0.r.r suffix6298 = some suffix6331 := by decide +kernel

private theorem ok_root_9_4_0_b1_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.l.r.v).add T3_9.l.r.v).add T4_4.l.r.v).add T5_0.r.l.v) T1_1.l.r T2_4.l.r T3_9.l.r T4_4.l.r T5_0.r.l suffix6331 = some suffix6350 := by decide +kernel

private theorem ok_root_9_4_0_b1_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.l.r.v).add T3_9.l.r.v).add T4_4.l.r.v).add T5_0.r.r.v) T1_1.l.r T2_4.l.r T3_9.l.r T4_4.l.r T5_0.r.r suffix6350 = some suffix6383 := by decide +kernel

private theorem ok_root_9_4_0_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_4.l.v).add T3_9.l.v).add T4_4.l.v).add T5_0.r.v) T1_1.l T2_4.l T3_9.l T4_4.l T5_0.r suffix5566 = some suffix6383 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_1.l T2_4.l T3_9.l T4_4.l T5_0.r suffix5567 = some suffix6383
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5991)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5767)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5667)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5633)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5600)
            · exact ok_root_9_4_0_b1_b0
            · exact ok_root_9_4_0_b1_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5634)
            · exact ok_root_9_4_0_b1_b2
            · exact ok_root_9_4_0_b1_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5733)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5700)
            · exact ok_root_9_4_0_b1_b4
            · exact ok_root_9_4_0_b1_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5734)
            · exact ok_root_9_4_0_b1_b6
            · exact ok_root_9_4_0_b1_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5867)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5833)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5800)
            · exact ok_root_9_4_0_b1_b8
            · exact ok_root_9_4_0_b1_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5834)
            · exact ok_root_9_4_0_b1_b10
            · exact ok_root_9_4_0_b1_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5933)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5900)
            · exact ok_root_9_4_0_b1_b12
            · exact ok_root_9_4_0_b1_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5958)
            · exact ok_root_9_4_0_b1_b14
            · exact ok_root_9_4_0_b1_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6169)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6088)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6055)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6022)
            · exact ok_root_9_4_0_b1_b16
            · exact ok_root_9_4_0_b1_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6056)
            · exact ok_root_9_4_0_b1_b18
            · exact ok_root_9_4_0_b1_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6136)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6105)
            · exact ok_root_9_4_0_b1_b20
            · exact ok_root_9_4_0_b1_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6137)
            · exact ok_root_9_4_0_b1_b22
            · exact ok_root_9_4_0_b1_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6267)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6234)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6201)
            · exact ok_root_9_4_0_b1_b24
            · exact ok_root_9_4_0_b1_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6235)
            · exact ok_root_9_4_0_b1_b26
            · exact ok_root_9_4_0_b1_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6331)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6298)
            · exact ok_root_9_4_0_b1_b28
            · exact ok_root_9_4_0_b1_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6350)
            · exact ok_root_9_4_0_b1_b30
            · exact ok_root_9_4_0_b1_b31

private theorem ok_root_9_4_0_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_4.l.v).add T3_9.l.v).add T4_4.r.v).add T5_0.l.v) T1_1.l T2_4.l T3_9.l T4_4.r T5_0.l suffix6383 = some suffix6384 := by decide +kernel

private theorem ok_root_9_4_0_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_4.l.v).add T3_9.l.v).add T4_4.r.v).add T5_0.r.v) T1_1.l T2_4.l T3_9.l T4_4.r T5_0.r suffix6384 = some suffix6401 := by decide +kernel

private theorem ok_root_9_4_0_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_4.l.v).add T3_9.r.v).add T4_4.l.v).add T5_0.l.v) T1_1.l T2_4.l T3_9.r T4_4.l T5_0.l suffix6401 = some suffix6406 := by decide +kernel

private theorem ok_root_9_4_0_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_4.l.v).add T3_9.r.v).add T4_4.l.v).add T5_0.r.v) T1_1.l T2_4.l T3_9.r T4_4.l T5_0.r suffix6406 = some suffix6654 := by decide +kernel

private theorem ok_root_9_4_0_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_4.l.v).add T3_9.r.v).add T4_4.r.v).add T5_0.l.v) T1_1.l T2_4.l T3_9.r T4_4.r T5_0.l suffix6654 = some suffix6655 := by decide +kernel

private theorem ok_root_9_4_0_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_4.l.v).add T3_9.r.v).add T4_4.r.v).add T5_0.r.v) T1_1.l T2_4.l T3_9.r T4_4.r T5_0.r suffix6655 = some suffix6697 := by decide +kernel

private theorem ok_root_9_4_0_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_4.r.v).add T3_9.l.v).add T4_4.l.v).add T5_0.l.v) T1_1.l T2_4.r T3_9.l T4_4.l T5_0.l suffix6697 = some suffix6702 := by decide +kernel

private theorem ok_root_9_4_0_b9_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.r.l.v).add T3_9.l.l.v).add T4_4.l.l.v).add T5_0.r.l.v) T1_1.l.l T2_4.r.l T3_9.l.l T4_4.l.l T5_0.r.l suffix6703 = some suffix6719 := by decide +kernel

private theorem ok_root_9_4_0_b9_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.r.l.v).add T3_9.l.l.v).add T4_4.l.l.v).add T5_0.r.r.v) T1_1.l.l T2_4.r.l T3_9.l.l T4_4.l.l T5_0.r.r suffix6719 = some suffix6751 := by decide +kernel

private theorem ok_root_9_4_0_b9_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.r.l.v).add T3_9.l.l.v).add T4_4.l.r.v).add T5_0.r.l.v) T1_1.l.l T2_4.r.l T3_9.l.l T4_4.l.r T5_0.r.l suffix6751 = some suffix6752 := by decide +kernel

private theorem ok_root_9_4_0_b9_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.r.l.v).add T3_9.l.l.v).add T4_4.l.r.v).add T5_0.r.r.v) T1_1.l.l T2_4.r.l T3_9.l.l T4_4.l.r T5_0.r.r suffix6752 = some suffix6753 := by decide +kernel

private theorem ok_root_9_4_0_b9_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.r.l.v).add T3_9.l.r.v).add T4_4.l.l.v).add T5_0.r.l.v) T1_1.l.l T2_4.r.l T3_9.l.r T4_4.l.l T5_0.r.l suffix6753 = some suffix6778 := by decide +kernel

private theorem ok_root_9_4_0_b9_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.r.l.v).add T3_9.l.r.v).add T4_4.l.l.v).add T5_0.r.r.v) T1_1.l.l T2_4.r.l T3_9.l.r T4_4.l.l T5_0.r.r suffix6778 = some suffix6811 := by decide +kernel

private theorem ok_root_9_4_0_b9_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.r.l.v).add T3_9.l.r.v).add T4_4.l.r.v).add T5_0.r.l.v) T1_1.l.l T2_4.r.l T3_9.l.r T4_4.l.r T5_0.r.l suffix6811 = some suffix6812 := by decide +kernel

private theorem ok_root_9_4_0_b9_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.r.l.v).add T3_9.l.r.v).add T4_4.l.r.v).add T5_0.r.r.v) T1_1.l.l T2_4.r.l T3_9.l.r T4_4.l.r T5_0.r.r suffix6812 = some suffix6844 := by decide +kernel

private theorem ok_root_9_4_0_b9_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.r.r.v).add T3_9.l.l.v).add T4_4.l.l.v).add T5_0.r.l.v) T1_1.l.l T2_4.r.r T3_9.l.l T4_4.l.l T5_0.r.l suffix6844 = some suffix6844 := by decide +kernel

private theorem ok_root_9_4_0_b9_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.r.r.v).add T3_9.l.l.v).add T4_4.l.l.v).add T5_0.r.r.v) T1_1.l.l T2_4.r.r T3_9.l.l T4_4.l.l T5_0.r.r suffix6844 = some suffix6845 := by decide +kernel

private theorem ok_root_9_4_0_b9_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.r.r.v).add T3_9.l.l.v).add T4_4.l.r.v).add T5_0.r.l.v) T1_1.l.l T2_4.r.r T3_9.l.l T4_4.l.r T5_0.r.l suffix6845 = some suffix6845 := by decide +kernel

private theorem ok_root_9_4_0_b9_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.r.r.v).add T3_9.l.l.v).add T4_4.l.r.v).add T5_0.r.r.v) T1_1.l.l T2_4.r.r T3_9.l.l T4_4.l.r T5_0.r.r suffix6845 = some suffix6846 := by decide +kernel

private theorem ok_root_9_4_0_b9_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.r.r.v).add T3_9.l.r.v).add T4_4.l.l.v).add T5_0.r.l.v) T1_1.l.l T2_4.r.r T3_9.l.r T4_4.l.l T5_0.r.l suffix6846 = some suffix6847 := by decide +kernel

private theorem ok_root_9_4_0_b9_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.r.r.v).add T3_9.l.r.v).add T4_4.l.l.v).add T5_0.r.r.v) T1_1.l.l T2_4.r.r T3_9.l.r T4_4.l.l T5_0.r.r suffix6847 = some suffix6848 := by decide +kernel

private theorem ok_root_9_4_0_b9_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.r.r.v).add T3_9.l.r.v).add T4_4.l.r.v).add T5_0.r.l.v) T1_1.l.l T2_4.r.r T3_9.l.r T4_4.l.r T5_0.r.l suffix6848 = some suffix6849 := by decide +kernel

private theorem ok_root_9_4_0_b9_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.r.r.v).add T3_9.l.r.v).add T4_4.l.r.v).add T5_0.r.r.v) T1_1.l.l T2_4.r.r T3_9.l.r T4_4.l.r T5_0.r.r suffix6849 = some suffix6850 := by decide +kernel

private theorem ok_root_9_4_0_b9_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.r.l.v).add T3_9.l.l.v).add T4_4.l.l.v).add T5_0.r.l.v) T1_1.l.r T2_4.r.l T3_9.l.l T4_4.l.l T5_0.r.l suffix6850 = some suffix6870 := by decide +kernel

private theorem ok_root_9_4_0_b9_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.r.l.v).add T3_9.l.l.v).add T4_4.l.l.v).add T5_0.r.r.v) T1_1.l.r T2_4.r.l T3_9.l.l T4_4.l.l T5_0.r.r suffix6870 = some suffix6903 := by decide +kernel

private theorem ok_root_9_4_0_b9_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.r.l.v).add T3_9.l.l.v).add T4_4.l.r.v).add T5_0.r.l.v) T1_1.l.r T2_4.r.l T3_9.l.l T4_4.l.r T5_0.r.l suffix6903 = some suffix6904 := by decide +kernel

private theorem ok_root_9_4_0_b9_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.r.l.v).add T3_9.l.l.v).add T4_4.l.r.v).add T5_0.r.r.v) T1_1.l.r T2_4.r.l T3_9.l.l T4_4.l.r T5_0.r.r suffix6904 = some suffix6905 := by decide +kernel

private theorem ok_root_9_4_0_b9_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.r.l.v).add T3_9.l.r.v).add T4_4.l.l.v).add T5_0.r.l.v) T1_1.l.r T2_4.r.l T3_9.l.r T4_4.l.l T5_0.r.l suffix6905 = some suffix6932 := by decide +kernel

private theorem ok_root_9_4_0_b9_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.r.l.v).add T3_9.l.r.v).add T4_4.l.l.v).add T5_0.r.r.v) T1_1.l.r T2_4.r.l T3_9.l.r T4_4.l.l T5_0.r.r suffix6932 = some suffix6965 := by decide +kernel

private theorem ok_root_9_4_0_b9_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.r.l.v).add T3_9.l.r.v).add T4_4.l.r.v).add T5_0.r.l.v) T1_1.l.r T2_4.r.l T3_9.l.r T4_4.l.r T5_0.r.l suffix6965 = some suffix6975 := by decide +kernel

private theorem ok_root_9_4_0_b9_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.r.l.v).add T3_9.l.r.v).add T4_4.l.r.v).add T5_0.r.r.v) T1_1.l.r T2_4.r.l T3_9.l.r T4_4.l.r T5_0.r.r suffix6975 = some suffix7008 := by decide +kernel

private theorem ok_root_9_4_0_b9_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.r.r.v).add T3_9.l.l.v).add T4_4.l.l.v).add T5_0.r.l.v) T1_1.l.r T2_4.r.r T3_9.l.l T4_4.l.l T5_0.r.l suffix7008 = some suffix7009 := by decide +kernel

private theorem ok_root_9_4_0_b9_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.r.r.v).add T3_9.l.l.v).add T4_4.l.l.v).add T5_0.r.r.v) T1_1.l.r T2_4.r.r T3_9.l.l T4_4.l.l T5_0.r.r suffix7009 = some suffix7010 := by decide +kernel

private theorem ok_root_9_4_0_b9_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.r.r.v).add T3_9.l.l.v).add T4_4.l.r.v).add T5_0.r.l.v) T1_1.l.r T2_4.r.r T3_9.l.l T4_4.l.r T5_0.r.l suffix7010 = some suffix7010 := by decide +kernel

private theorem ok_root_9_4_0_b9_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.r.r.v).add T3_9.l.l.v).add T4_4.l.r.v).add T5_0.r.r.v) T1_1.l.r T2_4.r.r T3_9.l.l T4_4.l.r T5_0.r.r suffix7010 = some suffix7011 := by decide +kernel

private theorem ok_root_9_4_0_b9_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.r.r.v).add T3_9.l.r.v).add T4_4.l.l.v).add T5_0.r.l.v) T1_1.l.r T2_4.r.r T3_9.l.r T4_4.l.l T5_0.r.l suffix7011 = some suffix7012 := by decide +kernel

private theorem ok_root_9_4_0_b9_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.r.r.v).add T3_9.l.r.v).add T4_4.l.l.v).add T5_0.r.r.v) T1_1.l.r T2_4.r.r T3_9.l.r T4_4.l.l T5_0.r.r suffix7012 = some suffix7033 := by decide +kernel

private theorem ok_root_9_4_0_b9_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.r.r.v).add T3_9.l.r.v).add T4_4.l.r.v).add T5_0.r.l.v) T1_1.l.r T2_4.r.r T3_9.l.r T4_4.l.r T5_0.r.l suffix7033 = some suffix7034 := by decide +kernel

private theorem ok_root_9_4_0_b9_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.r.r.v).add T3_9.l.r.v).add T4_4.l.r.v).add T5_0.r.r.v) T1_1.l.r T2_4.r.r T3_9.l.r T4_4.l.r T5_0.r.r suffix7034 = some suffix7035 := by decide +kernel

private theorem ok_root_9_4_0_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_4.r.v).add T3_9.l.v).add T4_4.l.v).add T5_0.r.v) T1_1.l T2_4.r T3_9.l T4_4.l T5_0.r suffix6702 = some suffix7035 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_1.l T2_4.r T3_9.l T4_4.l T5_0.r suffix6703 = some suffix7035
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6850)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6844)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6753)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6751)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6719)
            · exact ok_root_9_4_0_b9_b0
            · exact ok_root_9_4_0_b9_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6752)
            · exact ok_root_9_4_0_b9_b2
            · exact ok_root_9_4_0_b9_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6811)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6778)
            · exact ok_root_9_4_0_b9_b4
            · exact ok_root_9_4_0_b9_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6812)
            · exact ok_root_9_4_0_b9_b6
            · exact ok_root_9_4_0_b9_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6846)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6845)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6844)
            · exact ok_root_9_4_0_b9_b8
            · exact ok_root_9_4_0_b9_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6845)
            · exact ok_root_9_4_0_b9_b10
            · exact ok_root_9_4_0_b9_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6848)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6847)
            · exact ok_root_9_4_0_b9_b12
            · exact ok_root_9_4_0_b9_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6849)
            · exact ok_root_9_4_0_b9_b14
            · exact ok_root_9_4_0_b9_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7008)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6905)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6903)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6870)
            · exact ok_root_9_4_0_b9_b16
            · exact ok_root_9_4_0_b9_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6904)
            · exact ok_root_9_4_0_b9_b18
            · exact ok_root_9_4_0_b9_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6965)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6932)
            · exact ok_root_9_4_0_b9_b20
            · exact ok_root_9_4_0_b9_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6975)
            · exact ok_root_9_4_0_b9_b22
            · exact ok_root_9_4_0_b9_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7011)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7010)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7009)
            · exact ok_root_9_4_0_b9_b24
            · exact ok_root_9_4_0_b9_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7010)
            · exact ok_root_9_4_0_b9_b26
            · exact ok_root_9_4_0_b9_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7033)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7012)
            · exact ok_root_9_4_0_b9_b28
            · exact ok_root_9_4_0_b9_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7034)
            · exact ok_root_9_4_0_b9_b30
            · exact ok_root_9_4_0_b9_b31

private theorem ok_root_9_4_0_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_4.r.v).add T3_9.l.v).add T4_4.r.v).add T5_0.l.v) T1_1.l T2_4.r T3_9.l T4_4.r T5_0.l suffix7035 = some suffix7035 := by decide +kernel

private theorem ok_root_9_4_0_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_4.r.v).add T3_9.l.v).add T4_4.r.v).add T5_0.r.v) T1_1.l T2_4.r T3_9.l T4_4.r T5_0.r suffix7035 = some suffix7044 := by decide +kernel

private theorem ok_root_9_4_0_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_4.r.v).add T3_9.r.v).add T4_4.l.v).add T5_0.l.v) T1_1.l T2_4.r T3_9.r T4_4.l T5_0.l suffix7044 = some suffix7047 := by decide +kernel

private theorem ok_root_9_4_0_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_4.r.v).add T3_9.r.v).add T4_4.l.v).add T5_0.r.v) T1_1.l T2_4.r T3_9.r T4_4.l T5_0.r suffix7047 = some suffix7285 := by decide +kernel

private theorem ok_root_9_4_0_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_4.r.v).add T3_9.r.v).add T4_4.r.v).add T5_0.l.v) T1_1.l T2_4.r T3_9.r T4_4.r T5_0.l suffix7285 = some suffix7286 := by decide +kernel

private theorem ok_root_9_4_0_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_4.r.v).add T3_9.r.v).add T4_4.r.v).add T5_0.r.v) T1_1.l T2_4.r T3_9.r T4_4.r T5_0.r suffix7286 = some suffix7325 := by decide +kernel

private theorem ok_root_9_4_0_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_4.l.v).add T3_9.l.v).add T4_4.l.v).add T5_0.l.v) T1_1.r T2_4.l T3_9.l T4_4.l T5_0.l suffix7325 = some suffix7328 := by decide +kernel

private theorem ok_root_9_4_0_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_4.l.v).add T3_9.l.v).add T4_4.l.v).add T5_0.r.v) T1_1.r T2_4.l T3_9.l T4_4.l T5_0.r suffix7328 = some suffix7411 := by decide +kernel

private theorem ok_root_9_4_0_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_4.l.v).add T3_9.l.v).add T4_4.r.v).add T5_0.l.v) T1_1.r T2_4.l T3_9.l T4_4.r T5_0.l suffix7411 = some suffix7411 := by decide +kernel

private theorem ok_root_9_4_0_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_4.l.v).add T3_9.l.v).add T4_4.r.v).add T5_0.r.v) T1_1.r T2_4.l T3_9.l T4_4.r T5_0.r suffix7411 = some suffix7412 := by decide +kernel

private theorem ok_root_9_4_0_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_4.l.v).add T3_9.r.v).add T4_4.l.v).add T5_0.l.v) T1_1.r T2_4.l T3_9.r T4_4.l T5_0.l suffix7412 = some suffix7412 := by decide +kernel

private theorem ok_root_9_4_0_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_4.l.v).add T3_9.r.v).add T4_4.l.v).add T5_0.r.v) T1_1.r T2_4.l T3_9.r T4_4.l T5_0.r suffix7412 = some suffix7419 := by decide +kernel

private theorem ok_root_9_4_0_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_4.l.v).add T3_9.r.v).add T4_4.r.v).add T5_0.l.v) T1_1.r T2_4.l T3_9.r T4_4.r T5_0.l suffix7419 = some suffix7419 := by decide +kernel

private theorem ok_root_9_4_0_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_4.l.v).add T3_9.r.v).add T4_4.r.v).add T5_0.r.v) T1_1.r T2_4.l T3_9.r T4_4.r T5_0.r suffix7419 = some suffix7423 := by decide +kernel

private theorem ok_root_9_4_0_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_4.r.v).add T3_9.l.v).add T4_4.l.v).add T5_0.l.v) T1_1.r T2_4.r T3_9.l T4_4.l T5_0.l suffix7423 = some suffix7425 := by decide +kernel

private theorem ok_root_9_4_0_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_4.r.v).add T3_9.l.v).add T4_4.l.v).add T5_0.r.v) T1_1.r T2_4.r T3_9.l T4_4.l T5_0.r suffix7425 = some suffix7564 := by decide +kernel

private theorem ok_root_9_4_0_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_4.r.v).add T3_9.l.v).add T4_4.r.v).add T5_0.l.v) T1_1.r T2_4.r T3_9.l T4_4.r T5_0.l suffix7564 = some suffix7564 := by decide +kernel

private theorem ok_root_9_4_0_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_4.r.v).add T3_9.l.v).add T4_4.r.v).add T5_0.r.v) T1_1.r T2_4.r T3_9.l T4_4.r T5_0.r suffix7564 = some suffix7567 := by decide +kernel

private theorem ok_root_9_4_0_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_4.r.v).add T3_9.r.v).add T4_4.l.v).add T5_0.l.v) T1_1.r T2_4.r T3_9.r T4_4.l T5_0.l suffix7567 = some suffix7568 := by decide +kernel

private theorem ok_root_9_4_0_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_4.r.v).add T3_9.r.v).add T4_4.l.v).add T5_0.r.v) T1_1.r T2_4.r T3_9.r T4_4.l T5_0.r suffix7568 = some suffix7675 := by decide +kernel

private theorem ok_root_9_4_0_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_4.r.v).add T3_9.r.v).add T4_4.r.v).add T5_0.l.v) T1_1.r T2_4.r T3_9.r T4_4.r T5_0.l suffix7675 = some suffix7675 := by decide +kernel

private theorem ok_root_9_4_0_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_4.r.v).add T3_9.r.v).add T4_4.r.v).add T5_0.r.v) T1_1.r T2_4.r T3_9.r T4_4.r T5_0.r suffix7675 = some suffix7682 := by decide +kernel

private theorem ok_root_9_4_0 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_1.v).add T2_4.v).add T3_9.v).add T4_4.v).add T5_0.v) T1_1 T2_4 T3_9 T4_4 T5_0 suffix5552 = some suffix7682 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_1 T2_4 T3_9 T4_4 T5_0 suffix5553 = some suffix7682
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7325)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6697)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6401)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6383)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5566)
            · exact ok_root_9_4_0_b0
            · exact ok_root_9_4_0_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6384)
            · exact ok_root_9_4_0_b2
            · exact ok_root_9_4_0_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6654)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6406)
            · exact ok_root_9_4_0_b4
            · exact ok_root_9_4_0_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6655)
            · exact ok_root_9_4_0_b6
            · exact ok_root_9_4_0_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7044)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7035)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6702)
            · exact ok_root_9_4_0_b8
            · exact ok_root_9_4_0_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7035)
            · exact ok_root_9_4_0_b10
            · exact ok_root_9_4_0_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7285)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7047)
            · exact ok_root_9_4_0_b12
            · exact ok_root_9_4_0_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7286)
            · exact ok_root_9_4_0_b14
            · exact ok_root_9_4_0_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7423)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7412)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7411)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7328)
            · exact ok_root_9_4_0_b16
            · exact ok_root_9_4_0_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7411)
            · exact ok_root_9_4_0_b18
            · exact ok_root_9_4_0_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7419)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7412)
            · exact ok_root_9_4_0_b20
            · exact ok_root_9_4_0_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7419)
            · exact ok_root_9_4_0_b22
            · exact ok_root_9_4_0_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7567)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7564)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7425)
            · exact ok_root_9_4_0_b24
            · exact ok_root_9_4_0_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7564)
            · exact ok_root_9_4_0_b26
            · exact ok_root_9_4_0_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7675)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7568)
            · exact ok_root_9_4_0_b28
            · exact ok_root_9_4_0_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7675)
            · exact ok_root_9_4_0_b30
            · exact ok_root_9_4_0_b31

private theorem ok_root_9_4_1_b0_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.l.l.v).add T3_9.l.l.v).add T4_4.l.l.v).add T5_1.l.l.v) T1_1.l.l T2_4.l.l T3_9.l.l T4_4.l.l T5_1.l.l suffix7684 = some suffix7717 := by decide +kernel

private theorem ok_root_9_4_1_b0_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.l.l.v).add T3_9.l.l.v).add T4_4.l.l.v).add T5_1.l.r.v) T1_1.l.l T2_4.l.l T3_9.l.l T4_4.l.l T5_1.l.r suffix7717 = some suffix7750 := by decide +kernel

private theorem ok_root_9_4_1_b0_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.l.l.v).add T3_9.l.l.v).add T4_4.l.r.v).add T5_1.l.l.v) T1_1.l.l T2_4.l.l T3_9.l.l T4_4.l.r T5_1.l.l suffix7750 = some suffix7783 := by decide +kernel

private theorem ok_root_9_4_1_b0_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.l.l.v).add T3_9.l.l.v).add T4_4.l.r.v).add T5_1.l.r.v) T1_1.l.l T2_4.l.l T3_9.l.l T4_4.l.r T5_1.l.r suffix7783 = some suffix7816 := by decide +kernel

private theorem ok_root_9_4_1_b0_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.l.l.v).add T3_9.l.r.v).add T4_4.l.l.v).add T5_1.l.l.v) T1_1.l.l T2_4.l.l T3_9.l.r T4_4.l.l T5_1.l.l suffix7816 = some suffix7849 := by decide +kernel

private theorem ok_root_9_4_1_b0_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.l.l.v).add T3_9.l.r.v).add T4_4.l.l.v).add T5_1.l.r.v) T1_1.l.l T2_4.l.l T3_9.l.r T4_4.l.l T5_1.l.r suffix7849 = some suffix7882 := by decide +kernel

private theorem ok_root_9_4_1_b0_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.l.l.v).add T3_9.l.r.v).add T4_4.l.r.v).add T5_1.l.l.v) T1_1.l.l T2_4.l.l T3_9.l.r T4_4.l.r T5_1.l.l suffix7882 = some suffix7915 := by decide +kernel

private theorem ok_root_9_4_1_b0_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.l.l.v).add T3_9.l.r.v).add T4_4.l.r.v).add T5_1.l.r.v) T1_1.l.l T2_4.l.l T3_9.l.r T4_4.l.r T5_1.l.r suffix7915 = some suffix7948 := by decide +kernel

private theorem ok_root_9_4_1_b0_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.l.r.v).add T3_9.l.l.v).add T4_4.l.l.v).add T5_1.l.l.v) T1_1.l.l T2_4.l.r T3_9.l.l T4_4.l.l T5_1.l.l suffix7948 = some suffix7981 := by decide +kernel

private theorem ok_root_9_4_1_b0_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.l.r.v).add T3_9.l.l.v).add T4_4.l.l.v).add T5_1.l.r.v) T1_1.l.l T2_4.l.r T3_9.l.l T4_4.l.l T5_1.l.r suffix7981 = some suffix8014 := by decide +kernel

private theorem ok_root_9_4_1_b0_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.l.r.v).add T3_9.l.l.v).add T4_4.l.r.v).add T5_1.l.l.v) T1_1.l.l T2_4.l.r T3_9.l.l T4_4.l.r T5_1.l.l suffix8014 = some suffix8047 := by decide +kernel

private theorem ok_root_9_4_1_b0_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.l.r.v).add T3_9.l.l.v).add T4_4.l.r.v).add T5_1.l.r.v) T1_1.l.l T2_4.l.r T3_9.l.l T4_4.l.r T5_1.l.r suffix8047 = some suffix8080 := by decide +kernel

private theorem ok_root_9_4_1_b0_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.l.r.v).add T3_9.l.r.v).add T4_4.l.l.v).add T5_1.l.l.v) T1_1.l.l T2_4.l.r T3_9.l.r T4_4.l.l T5_1.l.l suffix8080 = some suffix8113 := by decide +kernel

private theorem ok_root_9_4_1_b0_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.l.r.v).add T3_9.l.r.v).add T4_4.l.l.v).add T5_1.l.r.v) T1_1.l.l T2_4.l.r T3_9.l.r T4_4.l.l T5_1.l.r suffix8113 = some suffix8146 := by decide +kernel

private theorem ok_root_9_4_1_b0_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.l.r.v).add T3_9.l.r.v).add T4_4.l.r.v).add T5_1.l.l.v) T1_1.l.l T2_4.l.r T3_9.l.r T4_4.l.r T5_1.l.l suffix8146 = some suffix8179 := by decide +kernel

private theorem ok_root_9_4_1_b0_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.l.r.v).add T3_9.l.r.v).add T4_4.l.r.v).add T5_1.l.r.v) T1_1.l.l T2_4.l.r T3_9.l.r T4_4.l.r T5_1.l.r suffix8179 = some suffix8212 := by decide +kernel

private theorem ok_root_9_4_1_b0_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.l.l.v).add T3_9.l.l.v).add T4_4.l.l.v).add T5_1.l.l.v) T1_1.l.r T2_4.l.l T3_9.l.l T4_4.l.l T5_1.l.l suffix8212 = some suffix8245 := by decide +kernel

private theorem ok_root_9_4_1_b0_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.l.l.v).add T3_9.l.l.v).add T4_4.l.l.v).add T5_1.l.r.v) T1_1.l.r T2_4.l.l T3_9.l.l T4_4.l.l T5_1.l.r suffix8245 = some suffix8246 := by decide +kernel

private theorem ok_root_9_4_1_b0_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.l.l.v).add T3_9.l.l.v).add T4_4.l.r.v).add T5_1.l.l.v) T1_1.l.r T2_4.l.l T3_9.l.l T4_4.l.r T5_1.l.l suffix8246 = some suffix8279 := by decide +kernel

private theorem ok_root_9_4_1_b0_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.l.l.v).add T3_9.l.l.v).add T4_4.l.r.v).add T5_1.l.r.v) T1_1.l.r T2_4.l.l T3_9.l.l T4_4.l.r T5_1.l.r suffix8279 = some suffix8280 := by decide +kernel

private theorem ok_root_9_4_1_b0_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.l.l.v).add T3_9.l.r.v).add T4_4.l.l.v).add T5_1.l.l.v) T1_1.l.r T2_4.l.l T3_9.l.r T4_4.l.l T5_1.l.l suffix8280 = some suffix8313 := by decide +kernel

private theorem ok_root_9_4_1_b0_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.l.l.v).add T3_9.l.r.v).add T4_4.l.l.v).add T5_1.l.r.v) T1_1.l.r T2_4.l.l T3_9.l.r T4_4.l.l T5_1.l.r suffix8313 = some suffix8314 := by decide +kernel

private theorem ok_root_9_4_1_b0_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.l.l.v).add T3_9.l.r.v).add T4_4.l.r.v).add T5_1.l.l.v) T1_1.l.r T2_4.l.l T3_9.l.r T4_4.l.r T5_1.l.l suffix8314 = some suffix8347 := by decide +kernel

private theorem ok_root_9_4_1_b0_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.l.l.v).add T3_9.l.r.v).add T4_4.l.r.v).add T5_1.l.r.v) T1_1.l.r T2_4.l.l T3_9.l.r T4_4.l.r T5_1.l.r suffix8347 = some suffix8380 := by decide +kernel

private theorem ok_root_9_4_1_b0_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.l.r.v).add T3_9.l.l.v).add T4_4.l.l.v).add T5_1.l.l.v) T1_1.l.r T2_4.l.r T3_9.l.l T4_4.l.l T5_1.l.l suffix8380 = some suffix8413 := by decide +kernel

private theorem ok_root_9_4_1_b0_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.l.r.v).add T3_9.l.l.v).add T4_4.l.l.v).add T5_1.l.r.v) T1_1.l.r T2_4.l.r T3_9.l.l T4_4.l.l T5_1.l.r suffix8413 = some suffix8414 := by decide +kernel

private theorem ok_root_9_4_1_b0_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.l.r.v).add T3_9.l.l.v).add T4_4.l.r.v).add T5_1.l.l.v) T1_1.l.r T2_4.l.r T3_9.l.l T4_4.l.r T5_1.l.l suffix8414 = some suffix8447 := by decide +kernel

private theorem ok_root_9_4_1_b0_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.l.r.v).add T3_9.l.l.v).add T4_4.l.r.v).add T5_1.l.r.v) T1_1.l.r T2_4.l.r T3_9.l.l T4_4.l.r T5_1.l.r suffix8447 = some suffix8448 := by decide +kernel

private theorem ok_root_9_4_1_b0_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.l.r.v).add T3_9.l.r.v).add T4_4.l.l.v).add T5_1.l.l.v) T1_1.l.r T2_4.l.r T3_9.l.r T4_4.l.l T5_1.l.l suffix8448 = some suffix8481 := by decide +kernel

private theorem ok_root_9_4_1_b0_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.l.r.v).add T3_9.l.r.v).add T4_4.l.l.v).add T5_1.l.r.v) T1_1.l.r T2_4.l.r T3_9.l.r T4_4.l.l T5_1.l.r suffix8481 = some suffix8514 := by decide +kernel

private theorem ok_root_9_4_1_b0_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.l.r.v).add T3_9.l.r.v).add T4_4.l.r.v).add T5_1.l.l.v) T1_1.l.r T2_4.l.r T3_9.l.r T4_4.l.r T5_1.l.l suffix8514 = some suffix8547 := by decide +kernel

private theorem ok_root_9_4_1_b0_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.l.r.v).add T3_9.l.r.v).add T4_4.l.r.v).add T5_1.l.r.v) T1_1.l.r T2_4.l.r T3_9.l.r T4_4.l.r T5_1.l.r suffix8547 = some suffix8580 := by decide +kernel

private theorem ok_root_9_4_1_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_4.l.v).add T3_9.l.v).add T4_4.l.v).add T5_1.l.v) T1_1.l T2_4.l T3_9.l T4_4.l T5_1.l suffix7683 = some suffix8580 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_1.l T2_4.l T3_9.l T4_4.l T5_1.l suffix7684 = some suffix8580
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8212)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7948)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7816)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7750)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7717)
            · exact ok_root_9_4_1_b0_b0
            · exact ok_root_9_4_1_b0_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7783)
            · exact ok_root_9_4_1_b0_b2
            · exact ok_root_9_4_1_b0_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7882)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7849)
            · exact ok_root_9_4_1_b0_b4
            · exact ok_root_9_4_1_b0_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7915)
            · exact ok_root_9_4_1_b0_b6
            · exact ok_root_9_4_1_b0_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8080)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8014)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7981)
            · exact ok_root_9_4_1_b0_b8
            · exact ok_root_9_4_1_b0_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8047)
            · exact ok_root_9_4_1_b0_b10
            · exact ok_root_9_4_1_b0_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8146)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8113)
            · exact ok_root_9_4_1_b0_b12
            · exact ok_root_9_4_1_b0_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8179)
            · exact ok_root_9_4_1_b0_b14
            · exact ok_root_9_4_1_b0_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8380)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8280)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8246)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8245)
            · exact ok_root_9_4_1_b0_b16
            · exact ok_root_9_4_1_b0_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8279)
            · exact ok_root_9_4_1_b0_b18
            · exact ok_root_9_4_1_b0_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8314)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8313)
            · exact ok_root_9_4_1_b0_b20
            · exact ok_root_9_4_1_b0_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8347)
            · exact ok_root_9_4_1_b0_b22
            · exact ok_root_9_4_1_b0_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8448)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8414)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8413)
            · exact ok_root_9_4_1_b0_b24
            · exact ok_root_9_4_1_b0_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8447)
            · exact ok_root_9_4_1_b0_b26
            · exact ok_root_9_4_1_b0_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8514)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8481)
            · exact ok_root_9_4_1_b0_b28
            · exact ok_root_9_4_1_b0_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8547)
            · exact ok_root_9_4_1_b0_b30
            · exact ok_root_9_4_1_b0_b31

private theorem ok_root_9_4_1_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_4.l.v).add T3_9.l.v).add T4_4.l.v).add T5_1.r.v) T1_1.l T2_4.l T3_9.l T4_4.l T5_1.r suffix8580 = some suffix8606 := by decide +kernel

private theorem ok_root_9_4_1_b2_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.l.l.v).add T3_9.l.l.v).add T4_4.r.l.v).add T5_1.l.l.v) T1_1.l.l T2_4.l.l T3_9.l.l T4_4.r.l T5_1.l.l suffix8607 = some suffix8640 := by decide +kernel

private theorem ok_root_9_4_1_b2_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.l.l.v).add T3_9.l.l.v).add T4_4.r.l.v).add T5_1.l.r.v) T1_1.l.l T2_4.l.l T3_9.l.l T4_4.r.l T5_1.l.r suffix8640 = some suffix8673 := by decide +kernel

private theorem ok_root_9_4_1_b2_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.l.l.v).add T3_9.l.l.v).add T4_4.r.r.v).add T5_1.l.l.v) T1_1.l.l T2_4.l.l T3_9.l.l T4_4.r.r T5_1.l.l suffix8673 = some suffix8674 := by decide +kernel

private theorem ok_root_9_4_1_b2_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.l.l.v).add T3_9.l.l.v).add T4_4.r.r.v).add T5_1.l.r.v) T1_1.l.l T2_4.l.l T3_9.l.l T4_4.r.r T5_1.l.r suffix8674 = some suffix8675 := by decide +kernel

private theorem ok_root_9_4_1_b2_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.l.l.v).add T3_9.l.r.v).add T4_4.r.l.v).add T5_1.l.l.v) T1_1.l.l T2_4.l.l T3_9.l.r T4_4.r.l T5_1.l.l suffix8675 = some suffix8708 := by decide +kernel

private theorem ok_root_9_4_1_b2_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.l.l.v).add T3_9.l.r.v).add T4_4.r.l.v).add T5_1.l.r.v) T1_1.l.l T2_4.l.l T3_9.l.r T4_4.r.l T5_1.l.r suffix8708 = some suffix8741 := by decide +kernel

private theorem ok_root_9_4_1_b2_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.l.l.v).add T3_9.l.r.v).add T4_4.r.r.v).add T5_1.l.l.v) T1_1.l.l T2_4.l.l T3_9.l.r T4_4.r.r T5_1.l.l suffix8741 = some suffix8742 := by decide +kernel

private theorem ok_root_9_4_1_b2_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.l.l.v).add T3_9.l.r.v).add T4_4.r.r.v).add T5_1.l.r.v) T1_1.l.l T2_4.l.l T3_9.l.r T4_4.r.r T5_1.l.r suffix8742 = some suffix8743 := by decide +kernel

private theorem ok_root_9_4_1_b2_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.l.r.v).add T3_9.l.l.v).add T4_4.r.l.v).add T5_1.l.l.v) T1_1.l.l T2_4.l.r T3_9.l.l T4_4.r.l T5_1.l.l suffix8743 = some suffix8744 := by decide +kernel

private theorem ok_root_9_4_1_b2_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.l.r.v).add T3_9.l.l.v).add T4_4.r.l.v).add T5_1.l.r.v) T1_1.l.l T2_4.l.r T3_9.l.l T4_4.r.l T5_1.l.r suffix8744 = some suffix8774 := by decide +kernel

private theorem ok_root_9_4_1_b2_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.l.r.v).add T3_9.l.l.v).add T4_4.r.r.v).add T5_1.l.l.v) T1_1.l.l T2_4.l.r T3_9.l.l T4_4.r.r T5_1.l.l suffix8774 = some suffix8775 := by decide +kernel

private theorem ok_root_9_4_1_b2_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.l.r.v).add T3_9.l.l.v).add T4_4.r.r.v).add T5_1.l.r.v) T1_1.l.l T2_4.l.r T3_9.l.l T4_4.r.r T5_1.l.r suffix8775 = some suffix8776 := by decide +kernel

private theorem ok_root_9_4_1_b2_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.l.r.v).add T3_9.l.r.v).add T4_4.r.l.v).add T5_1.l.l.v) T1_1.l.l T2_4.l.r T3_9.l.r T4_4.r.l T5_1.l.l suffix8776 = some suffix8809 := by decide +kernel

private theorem ok_root_9_4_1_b2_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.l.r.v).add T3_9.l.r.v).add T4_4.r.l.v).add T5_1.l.r.v) T1_1.l.l T2_4.l.r T3_9.l.r T4_4.r.l T5_1.l.r suffix8809 = some suffix8842 := by decide +kernel

private theorem ok_root_9_4_1_b2_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.l.r.v).add T3_9.l.r.v).add T4_4.r.r.v).add T5_1.l.l.v) T1_1.l.l T2_4.l.r T3_9.l.r T4_4.r.r T5_1.l.l suffix8842 = some suffix8843 := by decide +kernel

private theorem ok_root_9_4_1_b2_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.l.r.v).add T3_9.l.r.v).add T4_4.r.r.v).add T5_1.l.r.v) T1_1.l.l T2_4.l.r T3_9.l.r T4_4.r.r T5_1.l.r suffix8843 = some suffix8844 := by decide +kernel

private theorem ok_root_9_4_1_b2_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.l.l.v).add T3_9.l.l.v).add T4_4.r.l.v).add T5_1.l.l.v) T1_1.l.r T2_4.l.l T3_9.l.l T4_4.r.l T5_1.l.l suffix8844 = some suffix8845 := by decide +kernel

private theorem ok_root_9_4_1_b2_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.l.l.v).add T3_9.l.l.v).add T4_4.r.l.v).add T5_1.l.r.v) T1_1.l.r T2_4.l.l T3_9.l.l T4_4.r.l T5_1.l.r suffix8845 = some suffix8846 := by decide +kernel

private theorem ok_root_9_4_1_b2_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.l.l.v).add T3_9.l.l.v).add T4_4.r.r.v).add T5_1.l.l.v) T1_1.l.r T2_4.l.l T3_9.l.l T4_4.r.r T5_1.l.l suffix8846 = some suffix8847 := by decide +kernel

private theorem ok_root_9_4_1_b2_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.l.l.v).add T3_9.l.l.v).add T4_4.r.r.v).add T5_1.l.r.v) T1_1.l.r T2_4.l.l T3_9.l.l T4_4.r.r T5_1.l.r suffix8847 = some suffix8848 := by decide +kernel

private theorem ok_root_9_4_1_b2_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.l.l.v).add T3_9.l.r.v).add T4_4.r.l.v).add T5_1.l.l.v) T1_1.l.r T2_4.l.l T3_9.l.r T4_4.r.l T5_1.l.l suffix8848 = some suffix8879 := by decide +kernel

private theorem ok_root_9_4_1_b2_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.l.l.v).add T3_9.l.r.v).add T4_4.r.l.v).add T5_1.l.r.v) T1_1.l.r T2_4.l.l T3_9.l.r T4_4.r.l T5_1.l.r suffix8879 = some suffix8911 := by decide +kernel

private theorem ok_root_9_4_1_b2_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.l.l.v).add T3_9.l.r.v).add T4_4.r.r.v).add T5_1.l.l.v) T1_1.l.r T2_4.l.l T3_9.l.r T4_4.r.r T5_1.l.l suffix8911 = some suffix8912 := by decide +kernel

private theorem ok_root_9_4_1_b2_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.l.l.v).add T3_9.l.r.v).add T4_4.r.r.v).add T5_1.l.r.v) T1_1.l.r T2_4.l.l T3_9.l.r T4_4.r.r T5_1.l.r suffix8912 = some suffix8913 := by decide +kernel

private theorem ok_root_9_4_1_b2_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.l.r.v).add T3_9.l.l.v).add T4_4.r.l.v).add T5_1.l.l.v) T1_1.l.r T2_4.l.r T3_9.l.l T4_4.r.l T5_1.l.l suffix8913 = some suffix8914 := by decide +kernel

private theorem ok_root_9_4_1_b2_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.l.r.v).add T3_9.l.l.v).add T4_4.r.l.v).add T5_1.l.r.v) T1_1.l.r T2_4.l.r T3_9.l.l T4_4.r.l T5_1.l.r suffix8914 = some suffix8915 := by decide +kernel

private theorem ok_root_9_4_1_b2_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.l.r.v).add T3_9.l.l.v).add T4_4.r.r.v).add T5_1.l.l.v) T1_1.l.r T2_4.l.r T3_9.l.l T4_4.r.r T5_1.l.l suffix8915 = some suffix8916 := by decide +kernel

private theorem ok_root_9_4_1_b2_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.l.r.v).add T3_9.l.l.v).add T4_4.r.r.v).add T5_1.l.r.v) T1_1.l.r T2_4.l.r T3_9.l.l T4_4.r.r T5_1.l.r suffix8916 = some suffix8917 := by decide +kernel

private theorem ok_root_9_4_1_b2_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.l.r.v).add T3_9.l.r.v).add T4_4.r.l.v).add T5_1.l.l.v) T1_1.l.r T2_4.l.r T3_9.l.r T4_4.r.l T5_1.l.l suffix8917 = some suffix8950 := by decide +kernel

private theorem ok_root_9_4_1_b2_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.l.r.v).add T3_9.l.r.v).add T4_4.r.l.v).add T5_1.l.r.v) T1_1.l.r T2_4.l.r T3_9.l.r T4_4.r.l T5_1.l.r suffix8950 = some suffix8983 := by decide +kernel

private theorem ok_root_9_4_1_b2_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.l.r.v).add T3_9.l.r.v).add T4_4.r.r.v).add T5_1.l.l.v) T1_1.l.r T2_4.l.r T3_9.l.r T4_4.r.r T5_1.l.l suffix8983 = some suffix8984 := by decide +kernel

private theorem ok_root_9_4_1_b2_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.l.r.v).add T3_9.l.r.v).add T4_4.r.r.v).add T5_1.l.r.v) T1_1.l.r T2_4.l.r T3_9.l.r T4_4.r.r T5_1.l.r suffix8984 = some suffix8985 := by decide +kernel

private theorem ok_root_9_4_1_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_4.l.v).add T3_9.l.v).add T4_4.r.v).add T5_1.l.v) T1_1.l T2_4.l T3_9.l T4_4.r T5_1.l suffix8606 = some suffix8985 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_1.l T2_4.l T3_9.l T4_4.r T5_1.l suffix8607 = some suffix8985
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8844)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8743)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8675)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8673)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8640)
            · exact ok_root_9_4_1_b2_b0
            · exact ok_root_9_4_1_b2_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8674)
            · exact ok_root_9_4_1_b2_b2
            · exact ok_root_9_4_1_b2_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8741)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8708)
            · exact ok_root_9_4_1_b2_b4
            · exact ok_root_9_4_1_b2_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8742)
            · exact ok_root_9_4_1_b2_b6
            · exact ok_root_9_4_1_b2_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8776)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8774)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8744)
            · exact ok_root_9_4_1_b2_b8
            · exact ok_root_9_4_1_b2_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8775)
            · exact ok_root_9_4_1_b2_b10
            · exact ok_root_9_4_1_b2_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8842)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8809)
            · exact ok_root_9_4_1_b2_b12
            · exact ok_root_9_4_1_b2_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8843)
            · exact ok_root_9_4_1_b2_b14
            · exact ok_root_9_4_1_b2_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8913)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8848)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8846)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8845)
            · exact ok_root_9_4_1_b2_b16
            · exact ok_root_9_4_1_b2_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8847)
            · exact ok_root_9_4_1_b2_b18
            · exact ok_root_9_4_1_b2_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8911)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8879)
            · exact ok_root_9_4_1_b2_b20
            · exact ok_root_9_4_1_b2_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8912)
            · exact ok_root_9_4_1_b2_b22
            · exact ok_root_9_4_1_b2_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8917)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8915)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8914)
            · exact ok_root_9_4_1_b2_b24
            · exact ok_root_9_4_1_b2_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8916)
            · exact ok_root_9_4_1_b2_b26
            · exact ok_root_9_4_1_b2_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8983)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8950)
            · exact ok_root_9_4_1_b2_b28
            · exact ok_root_9_4_1_b2_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8984)
            · exact ok_root_9_4_1_b2_b30
            · exact ok_root_9_4_1_b2_b31

private theorem ok_root_9_4_1_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_4.l.v).add T3_9.l.v).add T4_4.r.v).add T5_1.r.v) T1_1.l T2_4.l T3_9.l T4_4.r T5_1.r suffix8985 = some suffix9082 := by decide +kernel

private theorem ok_root_9_4_1_b4_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.l.l.v).add T3_9.r.l.v).add T4_4.l.l.v).add T5_1.l.l.v) T1_1.l.l T2_4.l.l T3_9.r.l T4_4.l.l T5_1.l.l suffix9083 = some suffix9115 := by decide +kernel

private theorem ok_root_9_4_1_b4_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.l.l.v).add T3_9.r.l.v).add T4_4.l.l.v).add T5_1.l.r.v) T1_1.l.l T2_4.l.l T3_9.r.l T4_4.l.l T5_1.l.r suffix9115 = some suffix9116 := by decide +kernel

private theorem ok_root_9_4_1_b4_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.l.l.v).add T3_9.r.l.v).add T4_4.l.r.v).add T5_1.l.l.v) T1_1.l.l T2_4.l.l T3_9.r.l T4_4.l.r T5_1.l.l suffix9116 = some suffix9149 := by decide +kernel

private theorem ok_root_9_4_1_b4_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.l.l.v).add T3_9.r.l.v).add T4_4.l.r.v).add T5_1.l.r.v) T1_1.l.l T2_4.l.l T3_9.r.l T4_4.l.r T5_1.l.r suffix9149 = some suffix9182 := by decide +kernel

private theorem ok_root_9_4_1_b4_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.l.l.v).add T3_9.r.r.v).add T4_4.l.l.v).add T5_1.l.l.v) T1_1.l.l T2_4.l.l T3_9.r.r T4_4.l.l T5_1.l.l suffix9182 = some suffix9183 := by decide +kernel

private theorem ok_root_9_4_1_b4_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.l.l.v).add T3_9.r.r.v).add T4_4.l.l.v).add T5_1.l.r.v) T1_1.l.l T2_4.l.l T3_9.r.r T4_4.l.l T5_1.l.r suffix9183 = some suffix9184 := by decide +kernel

private theorem ok_root_9_4_1_b4_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.l.l.v).add T3_9.r.r.v).add T4_4.l.r.v).add T5_1.l.l.v) T1_1.l.l T2_4.l.l T3_9.r.r T4_4.l.r T5_1.l.l suffix9184 = some suffix9185 := by decide +kernel

private theorem ok_root_9_4_1_b4_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.l.l.v).add T3_9.r.r.v).add T4_4.l.r.v).add T5_1.l.r.v) T1_1.l.l T2_4.l.l T3_9.r.r T4_4.l.r T5_1.l.r suffix9185 = some suffix9186 := by decide +kernel

private theorem ok_root_9_4_1_b4_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.l.r.v).add T3_9.r.l.v).add T4_4.l.l.v).add T5_1.l.l.v) T1_1.l.l T2_4.l.r T3_9.r.l T4_4.l.l T5_1.l.l suffix9186 = some suffix9219 := by decide +kernel

private theorem ok_root_9_4_1_b4_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.l.r.v).add T3_9.r.l.v).add T4_4.l.l.v).add T5_1.l.r.v) T1_1.l.l T2_4.l.r T3_9.r.l T4_4.l.l T5_1.l.r suffix9219 = some suffix9249 := by decide +kernel

private theorem ok_root_9_4_1_b4_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.l.r.v).add T3_9.r.l.v).add T4_4.l.r.v).add T5_1.l.l.v) T1_1.l.l T2_4.l.r T3_9.r.l T4_4.l.r T5_1.l.l suffix9249 = some suffix9282 := by decide +kernel

private theorem ok_root_9_4_1_b4_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.l.r.v).add T3_9.r.l.v).add T4_4.l.r.v).add T5_1.l.r.v) T1_1.l.l T2_4.l.r T3_9.r.l T4_4.l.r T5_1.l.r suffix9282 = some suffix9315 := by decide +kernel

private theorem ok_root_9_4_1_b4_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.l.r.v).add T3_9.r.r.v).add T4_4.l.l.v).add T5_1.l.l.v) T1_1.l.l T2_4.l.r T3_9.r.r T4_4.l.l T5_1.l.l suffix9315 = some suffix9316 := by decide +kernel

private theorem ok_root_9_4_1_b4_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.l.r.v).add T3_9.r.r.v).add T4_4.l.l.v).add T5_1.l.r.v) T1_1.l.l T2_4.l.r T3_9.r.r T4_4.l.l T5_1.l.r suffix9316 = some suffix9317 := by decide +kernel

private theorem ok_root_9_4_1_b4_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.l.r.v).add T3_9.r.r.v).add T4_4.l.r.v).add T5_1.l.l.v) T1_1.l.l T2_4.l.r T3_9.r.r T4_4.l.r T5_1.l.l suffix9317 = some suffix9318 := by decide +kernel

private theorem ok_root_9_4_1_b4_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.l.r.v).add T3_9.r.r.v).add T4_4.l.r.v).add T5_1.l.r.v) T1_1.l.l T2_4.l.r T3_9.r.r T4_4.l.r T5_1.l.r suffix9318 = some suffix9319 := by decide +kernel

private theorem ok_root_9_4_1_b4_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.l.l.v).add T3_9.r.l.v).add T4_4.l.l.v).add T5_1.l.l.v) T1_1.l.r T2_4.l.l T3_9.r.l T4_4.l.l T5_1.l.l suffix9319 = some suffix9320 := by decide +kernel

private theorem ok_root_9_4_1_b4_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.l.l.v).add T3_9.r.l.v).add T4_4.l.l.v).add T5_1.l.r.v) T1_1.l.r T2_4.l.l T3_9.r.l T4_4.l.l T5_1.l.r suffix9320 = some suffix9321 := by decide +kernel

private theorem ok_root_9_4_1_b4_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.l.l.v).add T3_9.r.l.v).add T4_4.l.r.v).add T5_1.l.l.v) T1_1.l.r T2_4.l.l T3_9.r.l T4_4.l.r T5_1.l.l suffix9321 = some suffix9351 := by decide +kernel

private theorem ok_root_9_4_1_b4_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.l.l.v).add T3_9.r.l.v).add T4_4.l.r.v).add T5_1.l.r.v) T1_1.l.r T2_4.l.l T3_9.r.l T4_4.l.r T5_1.l.r suffix9351 = some suffix9352 := by decide +kernel

private theorem ok_root_9_4_1_b4_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.l.l.v).add T3_9.r.r.v).add T4_4.l.l.v).add T5_1.l.l.v) T1_1.l.r T2_4.l.l T3_9.r.r T4_4.l.l T5_1.l.l suffix9352 = some suffix9353 := by decide +kernel

private theorem ok_root_9_4_1_b4_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.l.l.v).add T3_9.r.r.v).add T4_4.l.l.v).add T5_1.l.r.v) T1_1.l.r T2_4.l.l T3_9.r.r T4_4.l.l T5_1.l.r suffix9353 = some suffix9353 := by decide +kernel

private theorem ok_root_9_4_1_b4_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.l.l.v).add T3_9.r.r.v).add T4_4.l.r.v).add T5_1.l.l.v) T1_1.l.r T2_4.l.l T3_9.r.r T4_4.l.r T5_1.l.l suffix9353 = some suffix9354 := by decide +kernel

private theorem ok_root_9_4_1_b4_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.l.l.v).add T3_9.r.r.v).add T4_4.l.r.v).add T5_1.l.r.v) T1_1.l.r T2_4.l.l T3_9.r.r T4_4.l.r T5_1.l.r suffix9354 = some suffix9355 := by decide +kernel

private theorem ok_root_9_4_1_b4_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.l.r.v).add T3_9.r.l.v).add T4_4.l.l.v).add T5_1.l.l.v) T1_1.l.r T2_4.l.r T3_9.r.l T4_4.l.l T5_1.l.l suffix9355 = some suffix9388 := by decide +kernel

private theorem ok_root_9_4_1_b4_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.l.r.v).add T3_9.r.l.v).add T4_4.l.l.v).add T5_1.l.r.v) T1_1.l.r T2_4.l.r T3_9.r.l T4_4.l.l T5_1.l.r suffix9388 = some suffix9389 := by decide +kernel

private theorem ok_root_9_4_1_b4_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.l.r.v).add T3_9.r.l.v).add T4_4.l.r.v).add T5_1.l.l.v) T1_1.l.r T2_4.l.r T3_9.r.l T4_4.l.r T5_1.l.l suffix9389 = some suffix9422 := by decide +kernel

private theorem ok_root_9_4_1_b4_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.l.r.v).add T3_9.r.l.v).add T4_4.l.r.v).add T5_1.l.r.v) T1_1.l.r T2_4.l.r T3_9.r.l T4_4.l.r T5_1.l.r suffix9422 = some suffix9455 := by decide +kernel

private theorem ok_root_9_4_1_b4_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.l.r.v).add T3_9.r.r.v).add T4_4.l.l.v).add T5_1.l.l.v) T1_1.l.r T2_4.l.r T3_9.r.r T4_4.l.l T5_1.l.l suffix9455 = some suffix9456 := by decide +kernel

private theorem ok_root_9_4_1_b4_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.l.r.v).add T3_9.r.r.v).add T4_4.l.l.v).add T5_1.l.r.v) T1_1.l.r T2_4.l.r T3_9.r.r T4_4.l.l T5_1.l.r suffix9456 = some suffix9457 := by decide +kernel

private theorem ok_root_9_4_1_b4_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.l.r.v).add T3_9.r.r.v).add T4_4.l.r.v).add T5_1.l.l.v) T1_1.l.r T2_4.l.r T3_9.r.r T4_4.l.r T5_1.l.l suffix9457 = some suffix9458 := by decide +kernel

private theorem ok_root_9_4_1_b4_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.l.r.v).add T3_9.r.r.v).add T4_4.l.r.v).add T5_1.l.r.v) T1_1.l.r T2_4.l.r T3_9.r.r T4_4.l.r T5_1.l.r suffix9458 = some suffix9459 := by decide +kernel

private theorem ok_root_9_4_1_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_4.l.v).add T3_9.r.v).add T4_4.l.v).add T5_1.l.v) T1_1.l T2_4.l T3_9.r T4_4.l T5_1.l suffix9082 = some suffix9459 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_1.l T2_4.l T3_9.r T4_4.l T5_1.l suffix9083 = some suffix9459
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9319)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9186)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9182)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9116)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9115)
            · exact ok_root_9_4_1_b4_b0
            · exact ok_root_9_4_1_b4_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9149)
            · exact ok_root_9_4_1_b4_b2
            · exact ok_root_9_4_1_b4_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9184)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9183)
            · exact ok_root_9_4_1_b4_b4
            · exact ok_root_9_4_1_b4_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9185)
            · exact ok_root_9_4_1_b4_b6
            · exact ok_root_9_4_1_b4_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9315)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9249)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9219)
            · exact ok_root_9_4_1_b4_b8
            · exact ok_root_9_4_1_b4_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9282)
            · exact ok_root_9_4_1_b4_b10
            · exact ok_root_9_4_1_b4_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9317)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9316)
            · exact ok_root_9_4_1_b4_b12
            · exact ok_root_9_4_1_b4_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9318)
            · exact ok_root_9_4_1_b4_b14
            · exact ok_root_9_4_1_b4_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9355)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9352)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9321)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9320)
            · exact ok_root_9_4_1_b4_b16
            · exact ok_root_9_4_1_b4_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9351)
            · exact ok_root_9_4_1_b4_b18
            · exact ok_root_9_4_1_b4_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9353)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9353)
            · exact ok_root_9_4_1_b4_b20
            · exact ok_root_9_4_1_b4_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9354)
            · exact ok_root_9_4_1_b4_b22
            · exact ok_root_9_4_1_b4_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9455)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9389)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9388)
            · exact ok_root_9_4_1_b4_b24
            · exact ok_root_9_4_1_b4_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9422)
            · exact ok_root_9_4_1_b4_b26
            · exact ok_root_9_4_1_b4_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9457)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9456)
            · exact ok_root_9_4_1_b4_b28
            · exact ok_root_9_4_1_b4_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9458)
            · exact ok_root_9_4_1_b4_b30
            · exact ok_root_9_4_1_b4_b31

private theorem ok_root_9_4_1_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_4.l.v).add T3_9.r.v).add T4_4.l.v).add T5_1.r.v) T1_1.l T2_4.l T3_9.r T4_4.l T5_1.r suffix9459 = some suffix9475 := by decide +kernel

private theorem ok_root_9_4_1_b6_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.l.l.v).add T3_9.r.l.v).add T4_4.r.l.v).add T5_1.l.l.v) T1_1.l.l T2_4.l.l T3_9.r.l T4_4.r.l T5_1.l.l suffix9476 = some suffix9509 := by decide +kernel

private theorem ok_root_9_4_1_b6_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.l.l.v).add T3_9.r.l.v).add T4_4.r.l.v).add T5_1.l.r.v) T1_1.l.l T2_4.l.l T3_9.r.l T4_4.r.l T5_1.l.r suffix9509 = some suffix9542 := by decide +kernel

private theorem ok_root_9_4_1_b6_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.l.l.v).add T3_9.r.l.v).add T4_4.r.r.v).add T5_1.l.l.v) T1_1.l.l T2_4.l.l T3_9.r.l T4_4.r.r T5_1.l.l suffix9542 = some suffix9543 := by decide +kernel

private theorem ok_root_9_4_1_b6_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.l.l.v).add T3_9.r.l.v).add T4_4.r.r.v).add T5_1.l.r.v) T1_1.l.l T2_4.l.l T3_9.r.l T4_4.r.r T5_1.l.r suffix9543 = some suffix9570 := by decide +kernel

private theorem ok_root_9_4_1_b6_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.l.l.v).add T3_9.r.r.v).add T4_4.r.l.v).add T5_1.l.l.v) T1_1.l.l T2_4.l.l T3_9.r.r T4_4.r.l T5_1.l.l suffix9570 = some suffix9571 := by decide +kernel

private theorem ok_root_9_4_1_b6_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.l.l.v).add T3_9.r.r.v).add T4_4.r.l.v).add T5_1.l.r.v) T1_1.l.l T2_4.l.l T3_9.r.r T4_4.r.l T5_1.l.r suffix9571 = some suffix9572 := by decide +kernel

private theorem ok_root_9_4_1_b6_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.l.l.v).add T3_9.r.r.v).add T4_4.r.r.v).add T5_1.l.l.v) T1_1.l.l T2_4.l.l T3_9.r.r T4_4.r.r T5_1.l.l suffix9572 = some suffix9573 := by decide +kernel

private theorem ok_root_9_4_1_b6_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.l.l.v).add T3_9.r.r.v).add T4_4.r.r.v).add T5_1.l.r.v) T1_1.l.l T2_4.l.l T3_9.r.r T4_4.r.r T5_1.l.r suffix9573 = some suffix9574 := by decide +kernel

private theorem ok_root_9_4_1_b6_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.l.r.v).add T3_9.r.l.v).add T4_4.r.l.v).add T5_1.l.l.v) T1_1.l.l T2_4.l.r T3_9.r.l T4_4.r.l T5_1.l.l suffix9574 = some suffix9607 := by decide +kernel

private theorem ok_root_9_4_1_b6_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.l.r.v).add T3_9.r.l.v).add T4_4.r.l.v).add T5_1.l.r.v) T1_1.l.l T2_4.l.r T3_9.r.l T4_4.r.l T5_1.l.r suffix9607 = some suffix9640 := by decide +kernel

private theorem ok_root_9_4_1_b6_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.l.r.v).add T3_9.r.l.v).add T4_4.r.r.v).add T5_1.l.l.v) T1_1.l.l T2_4.l.r T3_9.r.l T4_4.r.r T5_1.l.l suffix9640 = some suffix9641 := by decide +kernel

private theorem ok_root_9_4_1_b6_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.l.r.v).add T3_9.r.l.v).add T4_4.r.r.v).add T5_1.l.r.v) T1_1.l.l T2_4.l.r T3_9.r.l T4_4.r.r T5_1.l.r suffix9641 = some suffix9674 := by decide +kernel

private theorem ok_root_9_4_1_b6_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.l.r.v).add T3_9.r.r.v).add T4_4.r.l.v).add T5_1.l.l.v) T1_1.l.l T2_4.l.r T3_9.r.r T4_4.r.l T5_1.l.l suffix9674 = some suffix9707 := by decide +kernel

private theorem ok_root_9_4_1_b6_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.l.r.v).add T3_9.r.r.v).add T4_4.r.l.v).add T5_1.l.r.v) T1_1.l.l T2_4.l.r T3_9.r.r T4_4.r.l T5_1.l.r suffix9707 = some suffix9740 := by decide +kernel

private theorem ok_root_9_4_1_b6_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.l.r.v).add T3_9.r.r.v).add T4_4.r.r.v).add T5_1.l.l.v) T1_1.l.l T2_4.l.r T3_9.r.r T4_4.r.r T5_1.l.l suffix9740 = some suffix9741 := by decide +kernel

private theorem ok_root_9_4_1_b6_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.l.r.v).add T3_9.r.r.v).add T4_4.r.r.v).add T5_1.l.r.v) T1_1.l.l T2_4.l.r T3_9.r.r T4_4.r.r T5_1.l.r suffix9741 = some suffix9772 := by decide +kernel

private theorem ok_root_9_4_1_b6_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.l.l.v).add T3_9.r.l.v).add T4_4.r.l.v).add T5_1.l.l.v) T1_1.l.r T2_4.l.l T3_9.r.l T4_4.r.l T5_1.l.l suffix9772 = some suffix9773 := by decide +kernel

private theorem ok_root_9_4_1_b6_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.l.l.v).add T3_9.r.l.v).add T4_4.r.l.v).add T5_1.l.r.v) T1_1.l.r T2_4.l.l T3_9.r.l T4_4.r.l T5_1.l.r suffix9773 = some suffix9774 := by decide +kernel

private theorem ok_root_9_4_1_b6_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.l.l.v).add T3_9.r.l.v).add T4_4.r.r.v).add T5_1.l.l.v) T1_1.l.r T2_4.l.l T3_9.r.l T4_4.r.r T5_1.l.l suffix9774 = some suffix9775 := by decide +kernel

private theorem ok_root_9_4_1_b6_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.l.l.v).add T3_9.r.l.v).add T4_4.r.r.v).add T5_1.l.r.v) T1_1.l.r T2_4.l.l T3_9.r.l T4_4.r.r T5_1.l.r suffix9775 = some suffix9776 := by decide +kernel

private theorem ok_root_9_4_1_b6_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.l.l.v).add T3_9.r.r.v).add T4_4.r.l.v).add T5_1.l.l.v) T1_1.l.r T2_4.l.l T3_9.r.r T4_4.r.l T5_1.l.l suffix9776 = some suffix9777 := by decide +kernel

private theorem ok_root_9_4_1_b6_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.l.l.v).add T3_9.r.r.v).add T4_4.r.l.v).add T5_1.l.r.v) T1_1.l.r T2_4.l.l T3_9.r.r T4_4.r.l T5_1.l.r suffix9777 = some suffix9778 := by decide +kernel

private theorem ok_root_9_4_1_b6_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.l.l.v).add T3_9.r.r.v).add T4_4.r.r.v).add T5_1.l.l.v) T1_1.l.r T2_4.l.l T3_9.r.r T4_4.r.r T5_1.l.l suffix9778 = some suffix9779 := by decide +kernel

private theorem ok_root_9_4_1_b6_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.l.l.v).add T3_9.r.r.v).add T4_4.r.r.v).add T5_1.l.r.v) T1_1.l.r T2_4.l.l T3_9.r.r T4_4.r.r T5_1.l.r suffix9779 = some suffix9780 := by decide +kernel

private theorem ok_root_9_4_1_b6_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.l.r.v).add T3_9.r.l.v).add T4_4.r.l.v).add T5_1.l.l.v) T1_1.l.r T2_4.l.r T3_9.r.l T4_4.r.l T5_1.l.l suffix9780 = some suffix9813 := by decide +kernel

private theorem ok_root_9_4_1_b6_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.l.r.v).add T3_9.r.l.v).add T4_4.r.l.v).add T5_1.l.r.v) T1_1.l.r T2_4.l.r T3_9.r.l T4_4.r.l T5_1.l.r suffix9813 = some suffix9846 := by decide +kernel

private theorem ok_root_9_4_1_b6_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.l.r.v).add T3_9.r.l.v).add T4_4.r.r.v).add T5_1.l.l.v) T1_1.l.r T2_4.l.r T3_9.r.l T4_4.r.r T5_1.l.l suffix9846 = some suffix9847 := by decide +kernel

private theorem ok_root_9_4_1_b6_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.l.r.v).add T3_9.r.l.v).add T4_4.r.r.v).add T5_1.l.r.v) T1_1.l.r T2_4.l.r T3_9.r.l T4_4.r.r T5_1.l.r suffix9847 = some suffix9878 := by decide +kernel

private theorem ok_root_9_4_1_b6_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.l.r.v).add T3_9.r.r.v).add T4_4.r.l.v).add T5_1.l.l.v) T1_1.l.r T2_4.l.r T3_9.r.r T4_4.r.l T5_1.l.l suffix9878 = some suffix9905 := by decide +kernel

private theorem ok_root_9_4_1_b6_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.l.r.v).add T3_9.r.r.v).add T4_4.r.l.v).add T5_1.l.r.v) T1_1.l.r T2_4.l.r T3_9.r.r T4_4.r.l T5_1.l.r suffix9905 = some suffix9937 := by decide +kernel

private theorem ok_root_9_4_1_b6_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.l.r.v).add T3_9.r.r.v).add T4_4.r.r.v).add T5_1.l.l.v) T1_1.l.r T2_4.l.r T3_9.r.r T4_4.r.r T5_1.l.l suffix9937 = some suffix9938 := by decide +kernel

private theorem ok_root_9_4_1_b6_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.l.r.v).add T3_9.r.r.v).add T4_4.r.r.v).add T5_1.l.r.v) T1_1.l.r T2_4.l.r T3_9.r.r T4_4.r.r T5_1.l.r suffix9938 = some suffix9939 := by decide +kernel

private theorem ok_root_9_4_1_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_4.l.v).add T3_9.r.v).add T4_4.r.v).add T5_1.l.v) T1_1.l T2_4.l T3_9.r T4_4.r T5_1.l suffix9475 = some suffix9939 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_1.l T2_4.l T3_9.r T4_4.r T5_1.l suffix9476 = some suffix9939
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9772)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9574)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9570)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9542)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9509)
            · exact ok_root_9_4_1_b6_b0
            · exact ok_root_9_4_1_b6_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9543)
            · exact ok_root_9_4_1_b6_b2
            · exact ok_root_9_4_1_b6_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9572)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9571)
            · exact ok_root_9_4_1_b6_b4
            · exact ok_root_9_4_1_b6_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9573)
            · exact ok_root_9_4_1_b6_b6
            · exact ok_root_9_4_1_b6_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9674)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9640)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9607)
            · exact ok_root_9_4_1_b6_b8
            · exact ok_root_9_4_1_b6_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9641)
            · exact ok_root_9_4_1_b6_b10
            · exact ok_root_9_4_1_b6_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9740)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9707)
            · exact ok_root_9_4_1_b6_b12
            · exact ok_root_9_4_1_b6_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9741)
            · exact ok_root_9_4_1_b6_b14
            · exact ok_root_9_4_1_b6_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9780)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9776)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9774)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9773)
            · exact ok_root_9_4_1_b6_b16
            · exact ok_root_9_4_1_b6_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9775)
            · exact ok_root_9_4_1_b6_b18
            · exact ok_root_9_4_1_b6_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9778)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9777)
            · exact ok_root_9_4_1_b6_b20
            · exact ok_root_9_4_1_b6_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9779)
            · exact ok_root_9_4_1_b6_b22
            · exact ok_root_9_4_1_b6_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9878)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9846)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9813)
            · exact ok_root_9_4_1_b6_b24
            · exact ok_root_9_4_1_b6_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9847)
            · exact ok_root_9_4_1_b6_b26
            · exact ok_root_9_4_1_b6_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9937)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9905)
            · exact ok_root_9_4_1_b6_b28
            · exact ok_root_9_4_1_b6_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9938)
            · exact ok_root_9_4_1_b6_b30
            · exact ok_root_9_4_1_b6_b31

private theorem ok_root_9_4_1_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_4.l.v).add T3_9.r.v).add T4_4.r.v).add T5_1.r.v) T1_1.l T2_4.l T3_9.r T4_4.r T5_1.r suffix9939 = some suffix10107 := by decide +kernel

private theorem ok_root_9_4_1_b8_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.r.l.v).add T3_9.l.l.v).add T4_4.l.l.v).add T5_1.l.l.v) T1_1.l.l T2_4.r.l T3_9.l.l T4_4.l.l T5_1.l.l suffix10108 = some suffix10141 := by decide +kernel

private theorem ok_root_9_4_1_b8_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.r.l.v).add T3_9.l.l.v).add T4_4.l.l.v).add T5_1.l.r.v) T1_1.l.l T2_4.r.l T3_9.l.l T4_4.l.l T5_1.l.r suffix10141 = some suffix10142 := by decide +kernel

private theorem ok_root_9_4_1_b8_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.r.l.v).add T3_9.l.l.v).add T4_4.l.r.v).add T5_1.l.l.v) T1_1.l.l T2_4.r.l T3_9.l.l T4_4.l.r T5_1.l.l suffix10142 = some suffix10143 := by decide +kernel

private theorem ok_root_9_4_1_b8_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.r.l.v).add T3_9.l.l.v).add T4_4.l.r.v).add T5_1.l.r.v) T1_1.l.l T2_4.r.l T3_9.l.l T4_4.l.r T5_1.l.r suffix10143 = some suffix10144 := by decide +kernel

private theorem ok_root_9_4_1_b8_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.r.l.v).add T3_9.l.r.v).add T4_4.l.l.v).add T5_1.l.l.v) T1_1.l.l T2_4.r.l T3_9.l.r T4_4.l.l T5_1.l.l suffix10144 = some suffix10177 := by decide +kernel

private theorem ok_root_9_4_1_b8_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.r.l.v).add T3_9.l.r.v).add T4_4.l.l.v).add T5_1.l.r.v) T1_1.l.l T2_4.r.l T3_9.l.r T4_4.l.l T5_1.l.r suffix10177 = some suffix10208 := by decide +kernel

private theorem ok_root_9_4_1_b8_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.r.l.v).add T3_9.l.r.v).add T4_4.l.r.v).add T5_1.l.l.v) T1_1.l.l T2_4.r.l T3_9.l.r T4_4.l.r T5_1.l.l suffix10208 = some suffix10241 := by decide +kernel

private theorem ok_root_9_4_1_b8_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.r.l.v).add T3_9.l.r.v).add T4_4.l.r.v).add T5_1.l.r.v) T1_1.l.l T2_4.r.l T3_9.l.r T4_4.l.r T5_1.l.r suffix10241 = some suffix10274 := by decide +kernel

private theorem ok_root_9_4_1_b8_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.r.r.v).add T3_9.l.l.v).add T4_4.l.l.v).add T5_1.l.l.v) T1_1.l.l T2_4.r.r T3_9.l.l T4_4.l.l T5_1.l.l suffix10274 = some suffix10275 := by decide +kernel

private theorem ok_root_9_4_1_b8_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.r.r.v).add T3_9.l.l.v).add T4_4.l.l.v).add T5_1.l.r.v) T1_1.l.l T2_4.r.r T3_9.l.l T4_4.l.l T5_1.l.r suffix10275 = some suffix10276 := by decide +kernel

private theorem ok_root_9_4_1_b8_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.r.r.v).add T3_9.l.l.v).add T4_4.l.r.v).add T5_1.l.l.v) T1_1.l.l T2_4.r.r T3_9.l.l T4_4.l.r T5_1.l.l suffix10276 = some suffix10277 := by decide +kernel

private theorem ok_root_9_4_1_b8_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.r.r.v).add T3_9.l.l.v).add T4_4.l.r.v).add T5_1.l.r.v) T1_1.l.l T2_4.r.r T3_9.l.l T4_4.l.r T5_1.l.r suffix10277 = some suffix10278 := by decide +kernel

private theorem ok_root_9_4_1_b8_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.r.r.v).add T3_9.l.r.v).add T4_4.l.l.v).add T5_1.l.l.v) T1_1.l.l T2_4.r.r T3_9.l.r T4_4.l.l T5_1.l.l suffix10278 = some suffix10279 := by decide +kernel

private theorem ok_root_9_4_1_b8_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.r.r.v).add T3_9.l.r.v).add T4_4.l.l.v).add T5_1.l.r.v) T1_1.l.l T2_4.r.r T3_9.l.r T4_4.l.l T5_1.l.r suffix10279 = some suffix10280 := by decide +kernel

private theorem ok_root_9_4_1_b8_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.r.r.v).add T3_9.l.r.v).add T4_4.l.r.v).add T5_1.l.l.v) T1_1.l.l T2_4.r.r T3_9.l.r T4_4.l.r T5_1.l.l suffix10280 = some suffix10281 := by decide +kernel

private theorem ok_root_9_4_1_b8_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.r.r.v).add T3_9.l.r.v).add T4_4.l.r.v).add T5_1.l.r.v) T1_1.l.l T2_4.r.r T3_9.l.r T4_4.l.r T5_1.l.r suffix10281 = some suffix10282 := by decide +kernel

private theorem ok_root_9_4_1_b8_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.r.l.v).add T3_9.l.l.v).add T4_4.l.l.v).add T5_1.l.l.v) T1_1.l.r T2_4.r.l T3_9.l.l T4_4.l.l T5_1.l.l suffix10282 = some suffix10315 := by decide +kernel

private theorem ok_root_9_4_1_b8_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.r.l.v).add T3_9.l.l.v).add T4_4.l.l.v).add T5_1.l.r.v) T1_1.l.r T2_4.r.l T3_9.l.l T4_4.l.l T5_1.l.r suffix10315 = some suffix10316 := by decide +kernel

private theorem ok_root_9_4_1_b8_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.r.l.v).add T3_9.l.l.v).add T4_4.l.r.v).add T5_1.l.l.v) T1_1.l.r T2_4.r.l T3_9.l.l T4_4.l.r T5_1.l.l suffix10316 = some suffix10346 := by decide +kernel

private theorem ok_root_9_4_1_b8_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.r.l.v).add T3_9.l.l.v).add T4_4.l.r.v).add T5_1.l.r.v) T1_1.l.r T2_4.r.l T3_9.l.l T4_4.l.r T5_1.l.r suffix10346 = some suffix10347 := by decide +kernel

private theorem ok_root_9_4_1_b8_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.r.l.v).add T3_9.l.r.v).add T4_4.l.l.v).add T5_1.l.l.v) T1_1.l.r T2_4.r.l T3_9.l.r T4_4.l.l T5_1.l.l suffix10347 = some suffix10380 := by decide +kernel

private theorem ok_root_9_4_1_b8_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.r.l.v).add T3_9.l.r.v).add T4_4.l.l.v).add T5_1.l.r.v) T1_1.l.r T2_4.r.l T3_9.l.r T4_4.l.l T5_1.l.r suffix10380 = some suffix10412 := by decide +kernel

private theorem ok_root_9_4_1_b8_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.r.l.v).add T3_9.l.r.v).add T4_4.l.r.v).add T5_1.l.l.v) T1_1.l.r T2_4.r.l T3_9.l.r T4_4.l.r T5_1.l.l suffix10412 = some suffix10445 := by decide +kernel

private theorem ok_root_9_4_1_b8_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.r.l.v).add T3_9.l.r.v).add T4_4.l.r.v).add T5_1.l.r.v) T1_1.l.r T2_4.r.l T3_9.l.r T4_4.l.r T5_1.l.r suffix10445 = some suffix10478 := by decide +kernel

private theorem ok_root_9_4_1_b8_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.r.r.v).add T3_9.l.l.v).add T4_4.l.l.v).add T5_1.l.l.v) T1_1.l.r T2_4.r.r T3_9.l.l T4_4.l.l T5_1.l.l suffix10478 = some suffix10479 := by decide +kernel

private theorem ok_root_9_4_1_b8_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.r.r.v).add T3_9.l.l.v).add T4_4.l.l.v).add T5_1.l.r.v) T1_1.l.r T2_4.r.r T3_9.l.l T4_4.l.l T5_1.l.r suffix10479 = some suffix10480 := by decide +kernel

private theorem ok_root_9_4_1_b8_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.r.r.v).add T3_9.l.l.v).add T4_4.l.r.v).add T5_1.l.l.v) T1_1.l.r T2_4.r.r T3_9.l.l T4_4.l.r T5_1.l.l suffix10480 = some suffix10481 := by decide +kernel

private theorem ok_root_9_4_1_b8_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.r.r.v).add T3_9.l.l.v).add T4_4.l.r.v).add T5_1.l.r.v) T1_1.l.r T2_4.r.r T3_9.l.l T4_4.l.r T5_1.l.r suffix10481 = some suffix10482 := by decide +kernel

private theorem ok_root_9_4_1_b8_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.r.r.v).add T3_9.l.r.v).add T4_4.l.l.v).add T5_1.l.l.v) T1_1.l.r T2_4.r.r T3_9.l.r T4_4.l.l T5_1.l.l suffix10482 = some suffix10483 := by decide +kernel

private theorem ok_root_9_4_1_b8_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.r.r.v).add T3_9.l.r.v).add T4_4.l.l.v).add T5_1.l.r.v) T1_1.l.r T2_4.r.r T3_9.l.r T4_4.l.l T5_1.l.r suffix10483 = some suffix10484 := by decide +kernel

private theorem ok_root_9_4_1_b8_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.r.r.v).add T3_9.l.r.v).add T4_4.l.r.v).add T5_1.l.l.v) T1_1.l.r T2_4.r.r T3_9.l.r T4_4.l.r T5_1.l.l suffix10484 = some suffix10485 := by decide +kernel

private theorem ok_root_9_4_1_b8_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.r.r.v).add T3_9.l.r.v).add T4_4.l.r.v).add T5_1.l.r.v) T1_1.l.r T2_4.r.r T3_9.l.r T4_4.l.r T5_1.l.r suffix10485 = some suffix10486 := by decide +kernel

private theorem ok_root_9_4_1_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_4.r.v).add T3_9.l.v).add T4_4.l.v).add T5_1.l.v) T1_1.l T2_4.r T3_9.l T4_4.l T5_1.l suffix10107 = some suffix10486 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_1.l T2_4.r T3_9.l T4_4.l T5_1.l suffix10108 = some suffix10486
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10282)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10274)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10144)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10142)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10141)
            · exact ok_root_9_4_1_b8_b0
            · exact ok_root_9_4_1_b8_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10143)
            · exact ok_root_9_4_1_b8_b2
            · exact ok_root_9_4_1_b8_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10208)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10177)
            · exact ok_root_9_4_1_b8_b4
            · exact ok_root_9_4_1_b8_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10241)
            · exact ok_root_9_4_1_b8_b6
            · exact ok_root_9_4_1_b8_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10278)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10276)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10275)
            · exact ok_root_9_4_1_b8_b8
            · exact ok_root_9_4_1_b8_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10277)
            · exact ok_root_9_4_1_b8_b10
            · exact ok_root_9_4_1_b8_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10280)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10279)
            · exact ok_root_9_4_1_b8_b12
            · exact ok_root_9_4_1_b8_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10281)
            · exact ok_root_9_4_1_b8_b14
            · exact ok_root_9_4_1_b8_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10478)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10347)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10316)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10315)
            · exact ok_root_9_4_1_b8_b16
            · exact ok_root_9_4_1_b8_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10346)
            · exact ok_root_9_4_1_b8_b18
            · exact ok_root_9_4_1_b8_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10412)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10380)
            · exact ok_root_9_4_1_b8_b20
            · exact ok_root_9_4_1_b8_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10445)
            · exact ok_root_9_4_1_b8_b22
            · exact ok_root_9_4_1_b8_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10482)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10480)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10479)
            · exact ok_root_9_4_1_b8_b24
            · exact ok_root_9_4_1_b8_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10481)
            · exact ok_root_9_4_1_b8_b26
            · exact ok_root_9_4_1_b8_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10484)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10483)
            · exact ok_root_9_4_1_b8_b28
            · exact ok_root_9_4_1_b8_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10485)
            · exact ok_root_9_4_1_b8_b30
            · exact ok_root_9_4_1_b8_b31

private theorem ok_root_9_4_1_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_4.r.v).add T3_9.l.v).add T4_4.l.v).add T5_1.r.v) T1_1.l T2_4.r T3_9.l T4_4.l T5_1.r suffix10486 = some suffix10501 := by decide +kernel

private theorem ok_root_9_4_1_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_4.r.v).add T3_9.l.v).add T4_4.r.v).add T5_1.l.v) T1_1.l T2_4.r T3_9.l T4_4.r T5_1.l suffix10501 = some suffix10610 := by decide +kernel

private theorem ok_root_9_4_1_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_4.r.v).add T3_9.l.v).add T4_4.r.v).add T5_1.r.v) T1_1.l T2_4.r T3_9.l T4_4.r T5_1.r suffix10610 = some suffix10625 := by decide +kernel

private theorem ok_root_9_4_1_b12_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.r.l.v).add T3_9.r.l.v).add T4_4.l.l.v).add T5_1.l.l.v) T1_1.l.l T2_4.r.l T3_9.r.l T4_4.l.l T5_1.l.l suffix10626 = some suffix10659 := by decide +kernel

private theorem ok_root_9_4_1_b12_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.r.l.v).add T3_9.r.l.v).add T4_4.l.l.v).add T5_1.l.r.v) T1_1.l.l T2_4.r.l T3_9.r.l T4_4.l.l T5_1.l.r suffix10659 = some suffix10660 := by decide +kernel

private theorem ok_root_9_4_1_b12_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.r.l.v).add T3_9.r.l.v).add T4_4.l.r.v).add T5_1.l.l.v) T1_1.l.l T2_4.r.l T3_9.r.l T4_4.l.r T5_1.l.l suffix10660 = some suffix10693 := by decide +kernel

private theorem ok_root_9_4_1_b12_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.r.l.v).add T3_9.r.l.v).add T4_4.l.r.v).add T5_1.l.r.v) T1_1.l.l T2_4.r.l T3_9.r.l T4_4.l.r T5_1.l.r suffix10693 = some suffix10726 := by decide +kernel

private theorem ok_root_9_4_1_b12_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.r.l.v).add T3_9.r.r.v).add T4_4.l.l.v).add T5_1.l.l.v) T1_1.l.l T2_4.r.l T3_9.r.r T4_4.l.l T5_1.l.l suffix10726 = some suffix10727 := by decide +kernel

private theorem ok_root_9_4_1_b12_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.r.l.v).add T3_9.r.r.v).add T4_4.l.l.v).add T5_1.l.r.v) T1_1.l.l T2_4.r.l T3_9.r.r T4_4.l.l T5_1.l.r suffix10727 = some suffix10728 := by decide +kernel

private theorem ok_root_9_4_1_b12_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.r.l.v).add T3_9.r.r.v).add T4_4.l.r.v).add T5_1.l.l.v) T1_1.l.l T2_4.r.l T3_9.r.r T4_4.l.r T5_1.l.l suffix10728 = some suffix10761 := by decide +kernel

private theorem ok_root_9_4_1_b12_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.r.l.v).add T3_9.r.r.v).add T4_4.l.r.v).add T5_1.l.r.v) T1_1.l.l T2_4.r.l T3_9.r.r T4_4.l.r T5_1.l.r suffix10761 = some suffix10788 := by decide +kernel

private theorem ok_root_9_4_1_b12_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.r.r.v).add T3_9.r.l.v).add T4_4.l.l.v).add T5_1.l.l.v) T1_1.l.l T2_4.r.r T3_9.r.l T4_4.l.l T5_1.l.l suffix10788 = some suffix10789 := by decide +kernel

private theorem ok_root_9_4_1_b12_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.r.r.v).add T3_9.r.l.v).add T4_4.l.l.v).add T5_1.l.r.v) T1_1.l.l T2_4.r.r T3_9.r.l T4_4.l.l T5_1.l.r suffix10789 = some suffix10790 := by decide +kernel

private theorem ok_root_9_4_1_b12_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.r.r.v).add T3_9.r.l.v).add T4_4.l.r.v).add T5_1.l.l.v) T1_1.l.l T2_4.r.r T3_9.r.l T4_4.l.r T5_1.l.l suffix10790 = some suffix10791 := by decide +kernel

private theorem ok_root_9_4_1_b12_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.r.r.v).add T3_9.r.l.v).add T4_4.l.r.v).add T5_1.l.r.v) T1_1.l.l T2_4.r.r T3_9.r.l T4_4.l.r T5_1.l.r suffix10791 = some suffix10792 := by decide +kernel

private theorem ok_root_9_4_1_b12_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.r.r.v).add T3_9.r.r.v).add T4_4.l.l.v).add T5_1.l.l.v) T1_1.l.l T2_4.r.r T3_9.r.r T4_4.l.l T5_1.l.l suffix10792 = some suffix10793 := by decide +kernel

private theorem ok_root_9_4_1_b12_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.r.r.v).add T3_9.r.r.v).add T4_4.l.l.v).add T5_1.l.r.v) T1_1.l.l T2_4.r.r T3_9.r.r T4_4.l.l T5_1.l.r suffix10793 = some suffix10794 := by decide +kernel

private theorem ok_root_9_4_1_b12_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.r.r.v).add T3_9.r.r.v).add T4_4.l.r.v).add T5_1.l.l.v) T1_1.l.l T2_4.r.r T3_9.r.r T4_4.l.r T5_1.l.l suffix10794 = some suffix10795 := by decide +kernel

private theorem ok_root_9_4_1_b12_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.r.r.v).add T3_9.r.r.v).add T4_4.l.r.v).add T5_1.l.r.v) T1_1.l.l T2_4.r.r T3_9.r.r T4_4.l.r T5_1.l.r suffix10795 = some suffix10796 := by decide +kernel

private theorem ok_root_9_4_1_b12_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.r.l.v).add T3_9.r.l.v).add T4_4.l.l.v).add T5_1.l.l.v) T1_1.l.r T2_4.r.l T3_9.r.l T4_4.l.l T5_1.l.l suffix10796 = some suffix10829 := by decide +kernel

private theorem ok_root_9_4_1_b12_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.r.l.v).add T3_9.r.l.v).add T4_4.l.l.v).add T5_1.l.r.v) T1_1.l.r T2_4.r.l T3_9.r.l T4_4.l.l T5_1.l.r suffix10829 = some suffix10830 := by decide +kernel

private theorem ok_root_9_4_1_b12_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.r.l.v).add T3_9.r.l.v).add T4_4.l.r.v).add T5_1.l.l.v) T1_1.l.r T2_4.r.l T3_9.r.l T4_4.l.r T5_1.l.l suffix10830 = some suffix10863 := by decide +kernel

private theorem ok_root_9_4_1_b12_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.r.l.v).add T3_9.r.l.v).add T4_4.l.r.v).add T5_1.l.r.v) T1_1.l.r T2_4.r.l T3_9.r.l T4_4.l.r T5_1.l.r suffix10863 = some suffix10896 := by decide +kernel

private theorem ok_root_9_4_1_b12_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.r.l.v).add T3_9.r.r.v).add T4_4.l.l.v).add T5_1.l.l.v) T1_1.l.r T2_4.r.l T3_9.r.r T4_4.l.l T5_1.l.l suffix10896 = some suffix10897 := by decide +kernel

private theorem ok_root_9_4_1_b12_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.r.l.v).add T3_9.r.r.v).add T4_4.l.l.v).add T5_1.l.r.v) T1_1.l.r T2_4.r.l T3_9.r.r T4_4.l.l T5_1.l.r suffix10897 = some suffix10898 := by decide +kernel

private theorem ok_root_9_4_1_b12_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.r.l.v).add T3_9.r.r.v).add T4_4.l.r.v).add T5_1.l.l.v) T1_1.l.r T2_4.r.l T3_9.r.r T4_4.l.r T5_1.l.l suffix10898 = some suffix10931 := by decide +kernel

private theorem ok_root_9_4_1_b12_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.r.l.v).add T3_9.r.r.v).add T4_4.l.r.v).add T5_1.l.r.v) T1_1.l.r T2_4.r.l T3_9.r.r T4_4.l.r T5_1.l.r suffix10931 = some suffix10963 := by decide +kernel

private theorem ok_root_9_4_1_b12_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.r.r.v).add T3_9.r.l.v).add T4_4.l.l.v).add T5_1.l.l.v) T1_1.l.r T2_4.r.r T3_9.r.l T4_4.l.l T5_1.l.l suffix10963 = some suffix10990 := by decide +kernel

private theorem ok_root_9_4_1_b12_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.r.r.v).add T3_9.r.l.v).add T4_4.l.l.v).add T5_1.l.r.v) T1_1.l.r T2_4.r.r T3_9.r.l T4_4.l.l T5_1.l.r suffix10990 = some suffix10991 := by decide +kernel

private theorem ok_root_9_4_1_b12_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.r.r.v).add T3_9.r.l.v).add T4_4.l.r.v).add T5_1.l.l.v) T1_1.l.r T2_4.r.r T3_9.r.l T4_4.l.r T5_1.l.l suffix10991 = some suffix11024 := by decide +kernel

private theorem ok_root_9_4_1_b12_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.r.r.v).add T3_9.r.l.v).add T4_4.l.r.v).add T5_1.l.r.v) T1_1.l.r T2_4.r.r T3_9.r.l T4_4.l.r T5_1.l.r suffix11024 = some suffix11055 := by decide +kernel

private theorem ok_root_9_4_1_b12_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.r.r.v).add T3_9.r.r.v).add T4_4.l.l.v).add T5_1.l.l.v) T1_1.l.r T2_4.r.r T3_9.r.r T4_4.l.l T5_1.l.l suffix11055 = some suffix11056 := by decide +kernel

private theorem ok_root_9_4_1_b12_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.r.r.v).add T3_9.r.r.v).add T4_4.l.l.v).add T5_1.l.r.v) T1_1.l.r T2_4.r.r T3_9.r.r T4_4.l.l T5_1.l.r suffix11056 = some suffix11057 := by decide +kernel

private theorem ok_root_9_4_1_b12_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.r.r.v).add T3_9.r.r.v).add T4_4.l.r.v).add T5_1.l.l.v) T1_1.l.r T2_4.r.r T3_9.r.r T4_4.l.r T5_1.l.l suffix11057 = some suffix11088 := by decide +kernel

private theorem ok_root_9_4_1_b12_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.r.r.v).add T3_9.r.r.v).add T4_4.l.r.v).add T5_1.l.r.v) T1_1.l.r T2_4.r.r T3_9.r.r T4_4.l.r T5_1.l.r suffix11088 = some suffix11089 := by decide +kernel

private theorem ok_root_9_4_1_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_4.r.v).add T3_9.r.v).add T4_4.l.v).add T5_1.l.v) T1_1.l T2_4.r T3_9.r T4_4.l T5_1.l suffix10625 = some suffix11089 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_1.l T2_4.r T3_9.r T4_4.l T5_1.l suffix10626 = some suffix11089
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10796)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10788)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10726)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10660)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10659)
            · exact ok_root_9_4_1_b12_b0
            · exact ok_root_9_4_1_b12_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10693)
            · exact ok_root_9_4_1_b12_b2
            · exact ok_root_9_4_1_b12_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10728)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10727)
            · exact ok_root_9_4_1_b12_b4
            · exact ok_root_9_4_1_b12_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10761)
            · exact ok_root_9_4_1_b12_b6
            · exact ok_root_9_4_1_b12_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10792)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10790)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10789)
            · exact ok_root_9_4_1_b12_b8
            · exact ok_root_9_4_1_b12_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10791)
            · exact ok_root_9_4_1_b12_b10
            · exact ok_root_9_4_1_b12_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10794)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10793)
            · exact ok_root_9_4_1_b12_b12
            · exact ok_root_9_4_1_b12_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10795)
            · exact ok_root_9_4_1_b12_b14
            · exact ok_root_9_4_1_b12_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10963)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10896)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10830)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10829)
            · exact ok_root_9_4_1_b12_b16
            · exact ok_root_9_4_1_b12_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10863)
            · exact ok_root_9_4_1_b12_b18
            · exact ok_root_9_4_1_b12_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10898)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10897)
            · exact ok_root_9_4_1_b12_b20
            · exact ok_root_9_4_1_b12_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10931)
            · exact ok_root_9_4_1_b12_b22
            · exact ok_root_9_4_1_b12_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11055)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10991)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10990)
            · exact ok_root_9_4_1_b12_b24
            · exact ok_root_9_4_1_b12_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11024)
            · exact ok_root_9_4_1_b12_b26
            · exact ok_root_9_4_1_b12_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11057)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11056)
            · exact ok_root_9_4_1_b12_b28
            · exact ok_root_9_4_1_b12_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11088)
            · exact ok_root_9_4_1_b12_b30
            · exact ok_root_9_4_1_b12_b31

private theorem ok_root_9_4_1_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_4.r.v).add T3_9.r.v).add T4_4.l.v).add T5_1.r.v) T1_1.l T2_4.r T3_9.r T4_4.l T5_1.r suffix11089 = some suffix11104 := by decide +kernel

private theorem ok_root_9_4_1_b14_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.r.l.v).add T3_9.r.l.v).add T4_4.r.l.v).add T5_1.l.l.v) T1_1.l.l T2_4.r.l T3_9.r.l T4_4.r.l T5_1.l.l suffix11105 = some suffix11138 := by decide +kernel

private theorem ok_root_9_4_1_b14_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.r.l.v).add T3_9.r.l.v).add T4_4.r.l.v).add T5_1.l.r.v) T1_1.l.l T2_4.r.l T3_9.r.l T4_4.r.l T5_1.l.r suffix11138 = some suffix11171 := by decide +kernel

private theorem ok_root_9_4_1_b14_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.r.l.v).add T3_9.r.l.v).add T4_4.r.r.v).add T5_1.l.l.v) T1_1.l.l T2_4.r.l T3_9.r.l T4_4.r.r T5_1.l.l suffix11171 = some suffix11172 := by decide +kernel

private theorem ok_root_9_4_1_b14_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.r.l.v).add T3_9.r.l.v).add T4_4.r.r.v).add T5_1.l.r.v) T1_1.l.l T2_4.r.l T3_9.r.l T4_4.r.r T5_1.l.r suffix11172 = some suffix11189 := by decide +kernel

private theorem ok_root_9_4_1_b14_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.r.l.v).add T3_9.r.r.v).add T4_4.r.l.v).add T5_1.l.l.v) T1_1.l.l T2_4.r.l T3_9.r.r T4_4.r.l T5_1.l.l suffix11189 = some suffix11221 := by decide +kernel

private theorem ok_root_9_4_1_b14_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.r.l.v).add T3_9.r.r.v).add T4_4.r.l.v).add T5_1.l.r.v) T1_1.l.l T2_4.r.l T3_9.r.r T4_4.r.l T5_1.l.r suffix11221 = some suffix11254 := by decide +kernel

private theorem ok_root_9_4_1_b14_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.r.l.v).add T3_9.r.r.v).add T4_4.r.r.v).add T5_1.l.l.v) T1_1.l.l T2_4.r.l T3_9.r.r T4_4.r.r T5_1.l.l suffix11254 = some suffix11255 := by decide +kernel

private theorem ok_root_9_4_1_b14_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.r.l.v).add T3_9.r.r.v).add T4_4.r.r.v).add T5_1.l.r.v) T1_1.l.l T2_4.r.l T3_9.r.r T4_4.r.r T5_1.l.r suffix11255 = some suffix11256 := by decide +kernel

private theorem ok_root_9_4_1_b14_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.r.r.v).add T3_9.r.l.v).add T4_4.r.l.v).add T5_1.l.l.v) T1_1.l.l T2_4.r.r T3_9.r.l T4_4.r.l T5_1.l.l suffix11256 = some suffix11257 := by decide +kernel

private theorem ok_root_9_4_1_b14_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.r.r.v).add T3_9.r.l.v).add T4_4.r.l.v).add T5_1.l.r.v) T1_1.l.l T2_4.r.r T3_9.r.l T4_4.r.l T5_1.l.r suffix11257 = some suffix11258 := by decide +kernel

private theorem ok_root_9_4_1_b14_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.r.r.v).add T3_9.r.l.v).add T4_4.r.r.v).add T5_1.l.l.v) T1_1.l.l T2_4.r.r T3_9.r.l T4_4.r.r T5_1.l.l suffix11258 = some suffix11259 := by decide +kernel

private theorem ok_root_9_4_1_b14_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.r.r.v).add T3_9.r.l.v).add T4_4.r.r.v).add T5_1.l.r.v) T1_1.l.l T2_4.r.r T3_9.r.l T4_4.r.r T5_1.l.r suffix11259 = some suffix11260 := by decide +kernel

private theorem ok_root_9_4_1_b14_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.r.r.v).add T3_9.r.r.v).add T4_4.r.l.v).add T5_1.l.l.v) T1_1.l.l T2_4.r.r T3_9.r.r T4_4.r.l T5_1.l.l suffix11260 = some suffix11261 := by decide +kernel

private theorem ok_root_9_4_1_b14_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.r.r.v).add T3_9.r.r.v).add T4_4.r.l.v).add T5_1.l.r.v) T1_1.l.l T2_4.r.r T3_9.r.r T4_4.r.l T5_1.l.r suffix11261 = some suffix11262 := by decide +kernel

private theorem ok_root_9_4_1_b14_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.r.r.v).add T3_9.r.r.v).add T4_4.r.r.v).add T5_1.l.l.v) T1_1.l.l T2_4.r.r T3_9.r.r T4_4.r.r T5_1.l.l suffix11262 = some suffix11263 := by decide +kernel

private theorem ok_root_9_4_1_b14_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_4.r.r.v).add T3_9.r.r.v).add T4_4.r.r.v).add T5_1.l.r.v) T1_1.l.l T2_4.r.r T3_9.r.r T4_4.r.r T5_1.l.r suffix11263 = some suffix11264 := by decide +kernel

private theorem ok_root_9_4_1_b14_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.r.l.v).add T3_9.r.l.v).add T4_4.r.l.v).add T5_1.l.l.v) T1_1.l.r T2_4.r.l T3_9.r.l T4_4.r.l T5_1.l.l suffix11264 = some suffix11297 := by decide +kernel

private theorem ok_root_9_4_1_b14_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.r.l.v).add T3_9.r.l.v).add T4_4.r.l.v).add T5_1.l.r.v) T1_1.l.r T2_4.r.l T3_9.r.l T4_4.r.l T5_1.l.r suffix11297 = some suffix11330 := by decide +kernel

private theorem ok_root_9_4_1_b14_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.r.l.v).add T3_9.r.l.v).add T4_4.r.r.v).add T5_1.l.l.v) T1_1.l.r T2_4.r.l T3_9.r.l T4_4.r.r T5_1.l.l suffix11330 = some suffix11331 := by decide +kernel

private theorem ok_root_9_4_1_b14_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.r.l.v).add T3_9.r.l.v).add T4_4.r.r.v).add T5_1.l.r.v) T1_1.l.r T2_4.r.l T3_9.r.l T4_4.r.r T5_1.l.r suffix11331 = some suffix11332 := by decide +kernel

private theorem ok_root_9_4_1_b14_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.r.l.v).add T3_9.r.r.v).add T4_4.r.l.v).add T5_1.l.l.v) T1_1.l.r T2_4.r.l T3_9.r.r T4_4.r.l T5_1.l.l suffix11332 = some suffix11365 := by decide +kernel

private theorem ok_root_9_4_1_b14_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.r.l.v).add T3_9.r.r.v).add T4_4.r.l.v).add T5_1.l.r.v) T1_1.l.r T2_4.r.l T3_9.r.r T4_4.r.l T5_1.l.r suffix11365 = some suffix11366 := by decide +kernel

private theorem ok_root_9_4_1_b14_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.r.l.v).add T3_9.r.r.v).add T4_4.r.r.v).add T5_1.l.l.v) T1_1.l.r T2_4.r.l T3_9.r.r T4_4.r.r T5_1.l.l suffix11366 = some suffix11367 := by decide +kernel

private theorem ok_root_9_4_1_b14_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.r.l.v).add T3_9.r.r.v).add T4_4.r.r.v).add T5_1.l.r.v) T1_1.l.r T2_4.r.l T3_9.r.r T4_4.r.r T5_1.l.r suffix11367 = some suffix11368 := by decide +kernel

private theorem ok_root_9_4_1_b14_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.r.r.v).add T3_9.r.l.v).add T4_4.r.l.v).add T5_1.l.l.v) T1_1.l.r T2_4.r.r T3_9.r.l T4_4.r.l T5_1.l.l suffix11368 = some suffix11385 := by decide +kernel

private theorem ok_root_9_4_1_b14_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.r.r.v).add T3_9.r.l.v).add T4_4.r.l.v).add T5_1.l.r.v) T1_1.l.r T2_4.r.r T3_9.r.l T4_4.r.l T5_1.l.r suffix11385 = some suffix11386 := by decide +kernel

private theorem ok_root_9_4_1_b14_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.r.r.v).add T3_9.r.l.v).add T4_4.r.r.v).add T5_1.l.l.v) T1_1.l.r T2_4.r.r T3_9.r.l T4_4.r.r T5_1.l.l suffix11386 = some suffix11387 := by decide +kernel

private theorem ok_root_9_4_1_b14_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.r.r.v).add T3_9.r.l.v).add T4_4.r.r.v).add T5_1.l.r.v) T1_1.l.r T2_4.r.r T3_9.r.l T4_4.r.r T5_1.l.r suffix11387 = some suffix11388 := by decide +kernel

private theorem ok_root_9_4_1_b14_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.r.r.v).add T3_9.r.r.v).add T4_4.r.l.v).add T5_1.l.l.v) T1_1.l.r T2_4.r.r T3_9.r.r T4_4.r.l T5_1.l.l suffix11388 = some suffix11389 := by decide +kernel

private theorem ok_root_9_4_1_b14_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.r.r.v).add T3_9.r.r.v).add T4_4.r.l.v).add T5_1.l.r.v) T1_1.l.r T2_4.r.r T3_9.r.r T4_4.r.l T5_1.l.r suffix11389 = some suffix11390 := by decide +kernel

private theorem ok_root_9_4_1_b14_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.r.r.v).add T3_9.r.r.v).add T4_4.r.r.v).add T5_1.l.l.v) T1_1.l.r T2_4.r.r T3_9.r.r T4_4.r.r T5_1.l.l suffix11390 = some suffix11391 := by decide +kernel

private theorem ok_root_9_4_1_b14_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_4.r.r.v).add T3_9.r.r.v).add T4_4.r.r.v).add T5_1.l.r.v) T1_1.l.r T2_4.r.r T3_9.r.r T4_4.r.r T5_1.l.r suffix11391 = some suffix11392 := by decide +kernel

private theorem ok_root_9_4_1_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_4.r.v).add T3_9.r.v).add T4_4.r.v).add T5_1.l.v) T1_1.l T2_4.r T3_9.r T4_4.r T5_1.l suffix11104 = some suffix11392 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_1.l T2_4.r T3_9.r T4_4.r T5_1.l suffix11105 = some suffix11392
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11264)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11256)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11189)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11171)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11138)
            · exact ok_root_9_4_1_b14_b0
            · exact ok_root_9_4_1_b14_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11172)
            · exact ok_root_9_4_1_b14_b2
            · exact ok_root_9_4_1_b14_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11254)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11221)
            · exact ok_root_9_4_1_b14_b4
            · exact ok_root_9_4_1_b14_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11255)
            · exact ok_root_9_4_1_b14_b6
            · exact ok_root_9_4_1_b14_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11260)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11258)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11257)
            · exact ok_root_9_4_1_b14_b8
            · exact ok_root_9_4_1_b14_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11259)
            · exact ok_root_9_4_1_b14_b10
            · exact ok_root_9_4_1_b14_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11262)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11261)
            · exact ok_root_9_4_1_b14_b12
            · exact ok_root_9_4_1_b14_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11263)
            · exact ok_root_9_4_1_b14_b14
            · exact ok_root_9_4_1_b14_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11368)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11332)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11330)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11297)
            · exact ok_root_9_4_1_b14_b16
            · exact ok_root_9_4_1_b14_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11331)
            · exact ok_root_9_4_1_b14_b18
            · exact ok_root_9_4_1_b14_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11366)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11365)
            · exact ok_root_9_4_1_b14_b20
            · exact ok_root_9_4_1_b14_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11367)
            · exact ok_root_9_4_1_b14_b22
            · exact ok_root_9_4_1_b14_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11388)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11386)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11385)
            · exact ok_root_9_4_1_b14_b24
            · exact ok_root_9_4_1_b14_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11387)
            · exact ok_root_9_4_1_b14_b26
            · exact ok_root_9_4_1_b14_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11390)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11389)
            · exact ok_root_9_4_1_b14_b28
            · exact ok_root_9_4_1_b14_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11391)
            · exact ok_root_9_4_1_b14_b30
            · exact ok_root_9_4_1_b14_b31

private theorem ok_root_9_4_1_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_4.r.v).add T3_9.r.v).add T4_4.r.v).add T5_1.r.v) T1_1.l T2_4.r T3_9.r T4_4.r T5_1.r suffix11392 = some suffix11441 := by decide +kernel

private theorem ok_root_9_4_1_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_4.l.v).add T3_9.l.v).add T4_4.l.v).add T5_1.l.v) T1_1.r T2_4.l T3_9.l T4_4.l T5_1.l suffix11441 = some suffix11467 := by decide +kernel

private theorem ok_root_9_4_1_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_4.l.v).add T3_9.l.v).add T4_4.l.v).add T5_1.r.v) T1_1.r T2_4.l T3_9.l T4_4.l T5_1.r suffix11467 = some suffix11468 := by decide +kernel

private theorem ok_root_9_4_1_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_4.l.v).add T3_9.l.v).add T4_4.r.v).add T5_1.l.v) T1_1.r T2_4.l T3_9.l T4_4.r T5_1.l suffix11468 = some suffix11483 := by decide +kernel

private theorem ok_root_9_4_1_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_4.l.v).add T3_9.l.v).add T4_4.r.v).add T5_1.r.v) T1_1.r T2_4.l T3_9.l T4_4.r T5_1.r suffix11483 = some suffix11484 := by decide +kernel

private theorem ok_root_9_4_1_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_4.l.v).add T3_9.r.v).add T4_4.l.v).add T5_1.l.v) T1_1.r T2_4.l T3_9.r T4_4.l T5_1.l suffix11484 = some suffix11500 := by decide +kernel

private theorem ok_root_9_4_1_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_4.l.v).add T3_9.r.v).add T4_4.l.v).add T5_1.r.v) T1_1.r T2_4.l T3_9.r T4_4.l T5_1.r suffix11500 = some suffix11501 := by decide +kernel

private theorem ok_root_9_4_1_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_4.l.v).add T3_9.r.v).add T4_4.r.v).add T5_1.l.v) T1_1.r T2_4.l T3_9.r T4_4.r T5_1.l suffix11501 = some suffix11516 := by decide +kernel

private theorem ok_root_9_4_1_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_4.l.v).add T3_9.r.v).add T4_4.r.v).add T5_1.r.v) T1_1.r T2_4.l T3_9.r T4_4.r T5_1.r suffix11516 = some suffix11527 := by decide +kernel

private theorem ok_root_9_4_1_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_4.r.v).add T3_9.l.v).add T4_4.l.v).add T5_1.l.v) T1_1.r T2_4.r T3_9.l T4_4.l T5_1.l suffix11527 = some suffix11624 := by decide +kernel

private theorem ok_root_9_4_1_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_4.r.v).add T3_9.l.v).add T4_4.l.v).add T5_1.r.v) T1_1.r T2_4.r T3_9.l T4_4.l T5_1.r suffix11624 = some suffix11625 := by decide +kernel

private theorem ok_root_9_4_1_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_4.r.v).add T3_9.l.v).add T4_4.r.v).add T5_1.l.v) T1_1.r T2_4.r T3_9.l T4_4.r T5_1.l suffix11625 = some suffix11640 := by decide +kernel

private theorem ok_root_9_4_1_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_4.r.v).add T3_9.l.v).add T4_4.r.v).add T5_1.r.v) T1_1.r T2_4.r T3_9.l T4_4.r T5_1.r suffix11640 = some suffix11641 := by decide +kernel

private theorem ok_root_9_4_1_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_4.r.v).add T3_9.r.v).add T4_4.l.v).add T5_1.l.v) T1_1.r T2_4.r T3_9.r T4_4.l T5_1.l suffix11641 = some suffix11809 := by decide +kernel

private theorem ok_root_9_4_1_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_4.r.v).add T3_9.r.v).add T4_4.l.v).add T5_1.r.v) T1_1.r T2_4.r T3_9.r T4_4.l T5_1.r suffix11809 = some suffix11820 := by decide +kernel

private theorem ok_root_9_4_1_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_4.r.v).add T3_9.r.v).add T4_4.r.v).add T5_1.l.v) T1_1.r T2_4.r T3_9.r T4_4.r T5_1.l suffix11820 = some suffix11869 := by decide +kernel

private theorem ok_root_9_4_1_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_4.r.v).add T3_9.r.v).add T4_4.r.v).add T5_1.r.v) T1_1.r T2_4.r T3_9.r T4_4.r T5_1.r suffix11869 = some suffix11896 := by decide +kernel

private theorem ok_root_9_4_1 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_1.v).add T2_4.v).add T3_9.v).add T4_4.v).add T5_1.v) T1_1 T2_4 T3_9 T4_4 T5_1 suffix7682 = some suffix11896 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_1 T2_4 T3_9 T4_4 T5_1 suffix7683 = some suffix11896
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11441)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10107)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9082)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8606)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8580)
            · exact ok_root_9_4_1_b0
            · exact ok_root_9_4_1_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8985)
            · exact ok_root_9_4_1_b2
            · exact ok_root_9_4_1_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9475)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9459)
            · exact ok_root_9_4_1_b4
            · exact ok_root_9_4_1_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9939)
            · exact ok_root_9_4_1_b6
            · exact ok_root_9_4_1_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10625)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10501)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10486)
            · exact ok_root_9_4_1_b8
            · exact ok_root_9_4_1_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10610)
            · exact ok_root_9_4_1_b10
            · exact ok_root_9_4_1_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11104)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11089)
            · exact ok_root_9_4_1_b12
            · exact ok_root_9_4_1_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11392)
            · exact ok_root_9_4_1_b14
            · exact ok_root_9_4_1_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11527)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11484)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11468)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11467)
            · exact ok_root_9_4_1_b16
            · exact ok_root_9_4_1_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11483)
            · exact ok_root_9_4_1_b18
            · exact ok_root_9_4_1_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11501)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11500)
            · exact ok_root_9_4_1_b20
            · exact ok_root_9_4_1_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11516)
            · exact ok_root_9_4_1_b22
            · exact ok_root_9_4_1_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11641)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11625)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11624)
            · exact ok_root_9_4_1_b24
            · exact ok_root_9_4_1_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11640)
            · exact ok_root_9_4_1_b26
            · exact ok_root_9_4_1_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11820)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11809)
            · exact ok_root_9_4_1_b28
            · exact ok_root_9_4_1_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11869)
            · exact ok_root_9_4_1_b30
            · exact ok_root_9_4_1_b31

private theorem ok_root_9_4_2 : run_root_9_4 T5_2 suffix11896 = some suffix11906 := by decide +kernel

private theorem ok_root_9_4_3 : run_root_9_4 T5_3 suffix11906 = some suffix11906 := by decide +kernel

private theorem ok_root_9_4_4 : run_root_9_4 T5_4 suffix11906 = some suffix11906 := by decide +kernel

private theorem ok_root_9_4_5 : run_root_9_4 T5_5 suffix11906 = some suffix11906 := by decide +kernel

private theorem ok_root_9_4_6 : run_root_9_4 T5_6 suffix11906 = some suffix11906 := by decide +kernel

private theorem ok_root_9_4_7 : run_root_9_4 T5_7 suffix11906 = some suffix11906 := by decide +kernel

private theorem ok_root_9_4_8 : run_root_9_4 T5_8 suffix11906 = some suffix11906 := by decide +kernel

private theorem ok_root_9_4_9 : run_root_9_4 T5_9 suffix11906 = some suffix11906 := by decide +kernel

private theorem ok_root_9_4_10 : run_root_9_4 T5_10 suffix11906 = some suffix11906 := by decide +kernel

private theorem ok_root_9_4_11 : run_root_9_4 T5_11 suffix11906 = some suffix11907 := by decide +kernel

private theorem ok_root_9_4 : run_root_9 T4_4 suffix5552 = some suffix11907 := by
  have h12 : allH [] run_root_9_4 suffix11907 = some suffix11907 := rfl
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

private theorem ok_root_9_5 : run_root_9 T4_5 suffix11907 = some suffix11990 := by decide +kernel

private theorem ok_root_9_6 : run_root_9 T4_6 suffix11990 = some suffix11992 := by decide +kernel

private theorem ok_root_9_7 : run_root_9 T4_7 suffix11992 = some suffix11992 := by decide +kernel

private theorem ok_root_9_8 : run_root_9 T4_8 suffix11992 = some suffix11992 := by decide +kernel

private theorem ok_root_9_9 : run_root_9 T4_9 suffix11992 = some suffix11992 := by decide +kernel

private theorem ok_root_9_10 : run_root_9 T4_10 suffix11992 = some suffix11992 := by decide +kernel

private theorem ok_root_9_11 : run_root_9 T4_11 suffix11992 = some suffix11992 := by decide +kernel

private theorem ok_root_9 : run_root T3_9 suffix3039 = some suffix11992 := by
  have h12 : allH [] run_root_9 suffix11992 = some suffix11992 := rfl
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

private theorem ok_root_10 : run_root T3_10 suffix11992 = some suffix12157 := by decide +kernel

private theorem ok_root_11 : run_root T3_11 suffix12157 = some suffix12181 := by decide +kernel

private theorem ok_root : top3L cfg t2cfg (leafLH labs2 labT2 408) ((cfg.W0.add T1_1.v).add T2_4.v) T1_1 T2_4 L3 L4 L5 suffix0 = some suffix12181 := by
  have h12 : allH [] run_root suffix12181 = some suffix12181 := rfl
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
theorem checked : subL cfg t2cfg (leafLH labs2 labT2 408) T1_1 T2_4 L3 L4 L5 hints = true :=
  congrArg Option.isSome ok_root

#print axioms checked
run_cmd do
  for ax in ← Lean.collectAxioms ``checked do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do throwError "unexpected axiom {ax}"

end NoFourMUBs.KernelAtlas.X.SC175.Replay01_04

namespace NoFourMUBs.KernelAtlas.X.SC175
open NoFourMUBs.KernelAtlas
theorem sub2_1_4 : subL cfg t2cfg (leafLH labs2 labT2 408) T1_1 T2_4 L3 L4 L5 hs_1_4 = true := by
  rw [Replay01_04.original]
  exact Replay01_04.checked
#print axioms sub2_1_4
run_cmd do
  for ax in ← Lean.collectAxioms ``sub2_1_4 do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"
end NoFourMUBs.KernelAtlas.X.SC175
