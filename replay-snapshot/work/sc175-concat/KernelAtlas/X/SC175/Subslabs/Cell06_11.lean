import KernelAtlas.X.SC175.ReplaySteps
import KernelAtlas.X.SC175.L2Data
import KernelAtlas.X.SC175.HintData.Cell06_11
import KernelAtlas.Tangent2L
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay06_11
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

private theorem prepend {f : CT → List ℕ → Option (List ℕ)} {v : CT} {vs : List CT} {start next final : List ℕ}
    (first : f v start = some next) (rest : allH vs f next = some final) :
    allH (v::vs) f start = some final := by
  change (f v start).bind (allH vs f) = some final
  rw [first]
  exact rest

private noncomputable def run_root (v : CT) : List ℕ → Option (List ℕ) :=
  top4L cfg t2cfg (leafLH labs2 labT2 408) (((cfg.W0.add T1_6.v).add T2_11.v).add v.v) T1_6 T2_11 v L4 L5

private theorem ok_root_0 : run_root T3_0 suffix0 = some suffix24 := by decide +kernel

private theorem ok_root_1 : run_root T3_1 suffix24 = some suffix246 := by decide +kernel

private noncomputable def run_root_2 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_6.v).add T2_11.v).add T3_2.v).add v.v) T1_6 T2_11 T3_2 v L5

private theorem ok_root_2_0 : run_root_2 T4_0 suffix246 = some suffix246 := by decide +kernel

private theorem ok_root_2_1 : run_root_2 T4_1 suffix246 = some suffix248 := by decide +kernel

private theorem ok_root_2_2 : run_root_2 T4_2 suffix248 = some suffix342 := by decide +kernel

private noncomputable def run_root_2_3 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_6.v).add T2_11.v).add T3_2.v).add T4_3.v).add v.v) T1_6 T2_11 T3_2 T4_3 v

private theorem ok_root_2_3_0 : run_root_2_3 T5_0 suffix342 = some suffix342 := by decide +kernel

private theorem ok_root_2_3_1 : run_root_2_3 T5_1 suffix342 = some suffix352 := by decide +kernel

private theorem ok_root_2_3_2_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_11.l.v).add T3_2.l.v).add T4_3.l.v).add T5_2.l.v) T1_6.l T2_11.l T3_2.l T4_3.l T5_2.l suffix353 = some suffix380 := by decide +kernel

private theorem ok_root_2_3_2_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_11.l.v).add T3_2.l.v).add T4_3.l.v).add T5_2.r.v) T1_6.l T2_11.l T3_2.l T4_3.l T5_2.r suffix380 = some suffix620 := by decide +kernel

private theorem ok_root_2_3_2_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_11.l.v).add T3_2.l.v).add T4_3.r.v).add T5_2.l.v) T1_6.l T2_11.l T3_2.l T4_3.r T5_2.l suffix620 = some suffix631 := by decide +kernel

private theorem ok_root_2_3_2_b3_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_11.l.l.v).add T3_2.l.l.v).add T4_3.r.l.v).add T5_2.r.l.v) T1_6.l.l T2_11.l.l T3_2.l.l T4_3.r.l T5_2.r.l suffix632 = some suffix633 := by decide +kernel

private theorem ok_root_2_3_2_b3_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_11.l.l.v).add T3_2.l.l.v).add T4_3.r.l.v).add T5_2.r.r.v) T1_6.l.l T2_11.l.l T3_2.l.l T4_3.r.l T5_2.r.r suffix633 = some suffix634 := by decide +kernel

private theorem ok_root_2_3_2_b3_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_11.l.l.v).add T3_2.l.l.v).add T4_3.r.r.v).add T5_2.r.l.v) T1_6.l.l T2_11.l.l T3_2.l.l T4_3.r.r T5_2.r.l suffix634 = some suffix635 := by decide +kernel

private theorem ok_root_2_3_2_b3_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_11.l.l.v).add T3_2.l.l.v).add T4_3.r.r.v).add T5_2.r.r.v) T1_6.l.l T2_11.l.l T3_2.l.l T4_3.r.r T5_2.r.r suffix635 = some suffix636 := by decide +kernel

private theorem ok_root_2_3_2_b3_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_11.l.l.v).add T3_2.l.r.v).add T4_3.r.l.v).add T5_2.r.l.v) T1_6.l.l T2_11.l.l T3_2.l.r T4_3.r.l T5_2.r.l suffix636 = some suffix637 := by decide +kernel

private theorem ok_root_2_3_2_b3_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_11.l.l.v).add T3_2.l.r.v).add T4_3.r.l.v).add T5_2.r.r.v) T1_6.l.l T2_11.l.l T3_2.l.r T4_3.r.l T5_2.r.r suffix637 = some suffix638 := by decide +kernel

private theorem ok_root_2_3_2_b3_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_11.l.l.v).add T3_2.l.r.v).add T4_3.r.r.v).add T5_2.r.l.v) T1_6.l.l T2_11.l.l T3_2.l.r T4_3.r.r T5_2.r.l suffix638 = some suffix639 := by decide +kernel

private theorem ok_root_2_3_2_b3_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_11.l.l.v).add T3_2.l.r.v).add T4_3.r.r.v).add T5_2.r.r.v) T1_6.l.l T2_11.l.l T3_2.l.r T4_3.r.r T5_2.r.r suffix639 = some suffix640 := by decide +kernel

private theorem ok_root_2_3_2_b3_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_11.l.r.v).add T3_2.l.l.v).add T4_3.r.l.v).add T5_2.r.l.v) T1_6.l.l T2_11.l.r T3_2.l.l T4_3.r.l T5_2.r.l suffix640 = some suffix641 := by decide +kernel

private theorem ok_root_2_3_2_b3_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_11.l.r.v).add T3_2.l.l.v).add T4_3.r.l.v).add T5_2.r.r.v) T1_6.l.l T2_11.l.r T3_2.l.l T4_3.r.l T5_2.r.r suffix641 = some suffix642 := by decide +kernel

private theorem ok_root_2_3_2_b3_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_11.l.r.v).add T3_2.l.l.v).add T4_3.r.r.v).add T5_2.r.l.v) T1_6.l.l T2_11.l.r T3_2.l.l T4_3.r.r T5_2.r.l suffix642 = some suffix642 := by decide +kernel

private theorem ok_root_2_3_2_b3_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_11.l.r.v).add T3_2.l.l.v).add T4_3.r.r.v).add T5_2.r.r.v) T1_6.l.l T2_11.l.r T3_2.l.l T4_3.r.r T5_2.r.r suffix642 = some suffix643 := by decide +kernel

private theorem ok_root_2_3_2_b3_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_11.l.r.v).add T3_2.l.r.v).add T4_3.r.l.v).add T5_2.r.l.v) T1_6.l.l T2_11.l.r T3_2.l.r T4_3.r.l T5_2.r.l suffix643 = some suffix644 := by decide +kernel

private theorem ok_root_2_3_2_b3_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_11.l.r.v).add T3_2.l.r.v).add T4_3.r.l.v).add T5_2.r.r.v) T1_6.l.l T2_11.l.r T3_2.l.r T4_3.r.l T5_2.r.r suffix644 = some suffix645 := by decide +kernel

private theorem ok_root_2_3_2_b3_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_11.l.r.v).add T3_2.l.r.v).add T4_3.r.r.v).add T5_2.r.l.v) T1_6.l.l T2_11.l.r T3_2.l.r T4_3.r.r T5_2.r.l suffix645 = some suffix646 := by decide +kernel

private theorem ok_root_2_3_2_b3_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_11.l.r.v).add T3_2.l.r.v).add T4_3.r.r.v).add T5_2.r.r.v) T1_6.l.l T2_11.l.r T3_2.l.r T4_3.r.r T5_2.r.r suffix646 = some suffix647 := by decide +kernel

private theorem ok_root_2_3_2_b3_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_11.l.l.v).add T3_2.l.l.v).add T4_3.r.l.v).add T5_2.r.l.v) T1_6.l.r T2_11.l.l T3_2.l.l T4_3.r.l T5_2.r.l suffix647 = some suffix667 := by decide +kernel

private theorem ok_root_2_3_2_b3_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_11.l.l.v).add T3_2.l.l.v).add T4_3.r.l.v).add T5_2.r.r.v) T1_6.l.r T2_11.l.l T3_2.l.l T4_3.r.l T5_2.r.r suffix667 = some suffix693 := by decide +kernel

private theorem ok_root_2_3_2_b3_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_11.l.l.v).add T3_2.l.l.v).add T4_3.r.r.v).add T5_2.r.l.v) T1_6.l.r T2_11.l.l T3_2.l.l T4_3.r.r T5_2.r.l suffix693 = some suffix694 := by decide +kernel

private theorem ok_root_2_3_2_b3_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_11.l.l.v).add T3_2.l.l.v).add T4_3.r.r.v).add T5_2.r.r.v) T1_6.l.r T2_11.l.l T3_2.l.l T4_3.r.r T5_2.r.r suffix694 = some suffix695 := by decide +kernel

private theorem ok_root_2_3_2_b3_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_11.l.l.v).add T3_2.l.r.v).add T4_3.r.l.v).add T5_2.r.l.v) T1_6.l.r T2_11.l.l T3_2.l.r T4_3.r.l T5_2.r.l suffix695 = some suffix724 := by decide +kernel

private theorem ok_root_2_3_2_b3_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_11.l.l.v).add T3_2.l.r.v).add T4_3.r.l.v).add T5_2.r.r.v) T1_6.l.r T2_11.l.l T3_2.l.r T4_3.r.l T5_2.r.r suffix724 = some suffix757 := by decide +kernel

private theorem ok_root_2_3_2_b3_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_11.l.l.v).add T3_2.l.r.v).add T4_3.r.r.v).add T5_2.r.l.v) T1_6.l.r T2_11.l.l T3_2.l.r T4_3.r.r T5_2.r.l suffix757 = some suffix758 := by decide +kernel

private theorem ok_root_2_3_2_b3_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_11.l.l.v).add T3_2.l.r.v).add T4_3.r.r.v).add T5_2.r.r.v) T1_6.l.r T2_11.l.l T3_2.l.r T4_3.r.r T5_2.r.r suffix758 = some suffix775 := by decide +kernel

private theorem ok_root_2_3_2_b3_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_11.l.r.v).add T3_2.l.l.v).add T4_3.r.l.v).add T5_2.r.l.v) T1_6.l.r T2_11.l.r T3_2.l.l T4_3.r.l T5_2.r.l suffix775 = some suffix796 := by decide +kernel

private theorem ok_root_2_3_2_b3_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_11.l.r.v).add T3_2.l.l.v).add T4_3.r.l.v).add T5_2.r.r.v) T1_6.l.r T2_11.l.r T3_2.l.l T4_3.r.l T5_2.r.r suffix796 = some suffix818 := by decide +kernel

private theorem ok_root_2_3_2_b3_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_11.l.r.v).add T3_2.l.l.v).add T4_3.r.r.v).add T5_2.r.l.v) T1_6.l.r T2_11.l.r T3_2.l.l T4_3.r.r T5_2.r.l suffix818 = some suffix819 := by decide +kernel

private theorem ok_root_2_3_2_b3_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_11.l.r.v).add T3_2.l.l.v).add T4_3.r.r.v).add T5_2.r.r.v) T1_6.l.r T2_11.l.r T3_2.l.l T4_3.r.r T5_2.r.r suffix819 = some suffix820 := by decide +kernel

private theorem ok_root_2_3_2_b3_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_11.l.r.v).add T3_2.l.r.v).add T4_3.r.l.v).add T5_2.r.l.v) T1_6.l.r T2_11.l.r T3_2.l.r T4_3.r.l T5_2.r.l suffix820 = some suffix853 := by decide +kernel

private theorem ok_root_2_3_2_b3_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_11.l.r.v).add T3_2.l.r.v).add T4_3.r.l.v).add T5_2.r.r.v) T1_6.l.r T2_11.l.r T3_2.l.r T4_3.r.l T5_2.r.r suffix853 = some suffix886 := by decide +kernel

private theorem ok_root_2_3_2_b3_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_11.l.r.v).add T3_2.l.r.v).add T4_3.r.r.v).add T5_2.r.l.v) T1_6.l.r T2_11.l.r T3_2.l.r T4_3.r.r T5_2.r.l suffix886 = some suffix887 := by decide +kernel

private theorem ok_root_2_3_2_b3_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.r.v).add T2_11.l.r.v).add T3_2.l.r.v).add T4_3.r.r.v).add T5_2.r.r.v) T1_6.l.r T2_11.l.r T3_2.l.r T4_3.r.r T5_2.r.r suffix887 = some suffix919 := by decide +kernel

private theorem ok_root_2_3_2_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_11.l.v).add T3_2.l.v).add T4_3.r.v).add T5_2.r.v) T1_6.l T2_11.l T3_2.l T4_3.r T5_2.r suffix631 = some suffix919 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_6.l T2_11.l T3_2.l T4_3.r T5_2.r suffix632 = some suffix919
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix647)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix640)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix636)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix634)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix633)
            · exact ok_root_2_3_2_b3_b0
            · exact ok_root_2_3_2_b3_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix635)
            · exact ok_root_2_3_2_b3_b2
            · exact ok_root_2_3_2_b3_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix638)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix637)
            · exact ok_root_2_3_2_b3_b4
            · exact ok_root_2_3_2_b3_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix639)
            · exact ok_root_2_3_2_b3_b6
            · exact ok_root_2_3_2_b3_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix643)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix642)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix641)
            · exact ok_root_2_3_2_b3_b8
            · exact ok_root_2_3_2_b3_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix642)
            · exact ok_root_2_3_2_b3_b10
            · exact ok_root_2_3_2_b3_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix645)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix644)
            · exact ok_root_2_3_2_b3_b12
            · exact ok_root_2_3_2_b3_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix646)
            · exact ok_root_2_3_2_b3_b14
            · exact ok_root_2_3_2_b3_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix775)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix695)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix693)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix667)
            · exact ok_root_2_3_2_b3_b16
            · exact ok_root_2_3_2_b3_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix694)
            · exact ok_root_2_3_2_b3_b18
            · exact ok_root_2_3_2_b3_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix757)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix724)
            · exact ok_root_2_3_2_b3_b20
            · exact ok_root_2_3_2_b3_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix758)
            · exact ok_root_2_3_2_b3_b22
            · exact ok_root_2_3_2_b3_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix820)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix818)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix796)
            · exact ok_root_2_3_2_b3_b24
            · exact ok_root_2_3_2_b3_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix819)
            · exact ok_root_2_3_2_b3_b26
            · exact ok_root_2_3_2_b3_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix886)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix853)
            · exact ok_root_2_3_2_b3_b28
            · exact ok_root_2_3_2_b3_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix887)
            · exact ok_root_2_3_2_b3_b30
            · exact ok_root_2_3_2_b3_b31

private theorem ok_root_2_3_2_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_11.l.v).add T3_2.r.v).add T4_3.l.v).add T5_2.l.v) T1_6.l T2_11.l T3_2.r T4_3.l T5_2.l suffix919 = some suffix920 := by decide +kernel

private theorem ok_root_2_3_2_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_11.l.v).add T3_2.r.v).add T4_3.l.v).add T5_2.r.v) T1_6.l T2_11.l T3_2.r T4_3.l T5_2.r suffix920 = some suffix935 := by decide +kernel

private theorem ok_root_2_3_2_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_11.l.v).add T3_2.r.v).add T4_3.r.v).add T5_2.l.v) T1_6.l T2_11.l T3_2.r T4_3.r T5_2.l suffix935 = some suffix936 := by decide +kernel

private theorem ok_root_2_3_2_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_11.l.v).add T3_2.r.v).add T4_3.r.v).add T5_2.r.v) T1_6.l T2_11.l T3_2.r T4_3.r T5_2.r suffix936 = some suffix1033 := by decide +kernel

private theorem ok_root_2_3_2_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_11.r.v).add T3_2.l.v).add T4_3.l.v).add T5_2.l.v) T1_6.l T2_11.r T3_2.l T4_3.l T5_2.l suffix1033 = some suffix1044 := by decide +kernel

private theorem ok_root_2_3_2_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_11.r.v).add T3_2.l.v).add T4_3.l.v).add T5_2.r.v) T1_6.l T2_11.r T3_2.l T4_3.l T5_2.r suffix1044 = some suffix1059 := by decide +kernel

private theorem ok_root_2_3_2_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_11.r.v).add T3_2.l.v).add T4_3.r.v).add T5_2.l.v) T1_6.l T2_11.r T3_2.l T4_3.r T5_2.l suffix1059 = some suffix1060 := by decide +kernel

private theorem ok_root_2_3_2_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_11.r.v).add T3_2.l.v).add T4_3.r.v).add T5_2.r.v) T1_6.l T2_11.r T3_2.l T4_3.r T5_2.r suffix1060 = some suffix1076 := by decide +kernel

private theorem ok_root_2_3_2_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_11.r.v).add T3_2.r.v).add T4_3.l.v).add T5_2.l.v) T1_6.l T2_11.r T3_2.r T4_3.l T5_2.l suffix1076 = some suffix1077 := by decide +kernel

private theorem ok_root_2_3_2_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_11.r.v).add T3_2.r.v).add T4_3.l.v).add T5_2.r.v) T1_6.l T2_11.r T3_2.r T4_3.l T5_2.r suffix1077 = some suffix1092 := by decide +kernel

private theorem ok_root_2_3_2_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_11.r.v).add T3_2.r.v).add T4_3.r.v).add T5_2.l.v) T1_6.l T2_11.r T3_2.r T4_3.r T5_2.l suffix1092 = some suffix1093 := by decide +kernel

private theorem ok_root_2_3_2_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_11.r.v).add T3_2.r.v).add T4_3.r.v).add T5_2.r.v) T1_6.l T2_11.r T3_2.r T4_3.r T5_2.r suffix1093 = some suffix1183 := by decide +kernel

private theorem ok_root_2_3_2_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_11.l.v).add T3_2.l.v).add T4_3.l.v).add T5_2.l.v) T1_6.r T2_11.l T3_2.l T4_3.l T5_2.l suffix1183 = some suffix1280 := by decide +kernel

private theorem ok_root_2_3_2_b17_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.l.l.v).add T3_2.l.l.v).add T4_3.l.l.v).add T5_2.r.l.v) T1_6.r.l T2_11.l.l T3_2.l.l T4_3.l.l T5_2.r.l suffix1281 = some suffix1300 := by decide +kernel

private theorem ok_root_2_3_2_b17_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.l.l.v).add T3_2.l.l.v).add T4_3.l.l.v).add T5_2.r.r.v) T1_6.r.l T2_11.l.l T3_2.l.l T4_3.l.l T5_2.r.r suffix1300 = some suffix1301 := by decide +kernel

private theorem ok_root_2_3_2_b17_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.l.l.v).add T3_2.l.l.v).add T4_3.l.r.v).add T5_2.r.l.v) T1_6.r.l T2_11.l.l T3_2.l.l T4_3.l.r T5_2.r.l suffix1301 = some suffix1334 := by decide +kernel

private theorem ok_root_2_3_2_b17_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.l.l.v).add T3_2.l.l.v).add T4_3.l.r.v).add T5_2.r.r.v) T1_6.r.l T2_11.l.l T3_2.l.l T4_3.l.r T5_2.r.r suffix1334 = some suffix1364 := by decide +kernel

private theorem ok_root_2_3_2_b17_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.l.l.v).add T3_2.l.r.v).add T4_3.l.l.v).add T5_2.r.l.v) T1_6.r.l T2_11.l.l T3_2.l.r T4_3.l.l T5_2.r.l suffix1364 = some suffix1365 := by decide +kernel

private theorem ok_root_2_3_2_b17_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.l.l.v).add T3_2.l.r.v).add T4_3.l.l.v).add T5_2.r.r.v) T1_6.r.l T2_11.l.l T3_2.l.r T4_3.l.l T5_2.r.r suffix1365 = some suffix1366 := by decide +kernel

private theorem ok_root_2_3_2_b17_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.l.l.v).add T3_2.l.r.v).add T4_3.l.r.v).add T5_2.r.l.v) T1_6.r.l T2_11.l.l T3_2.l.r T4_3.l.r T5_2.r.l suffix1366 = some suffix1390 := by decide +kernel

private theorem ok_root_2_3_2_b17_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.l.l.v).add T3_2.l.r.v).add T4_3.l.r.v).add T5_2.r.r.v) T1_6.r.l T2_11.l.l T3_2.l.r T4_3.l.r T5_2.r.r suffix1390 = some suffix1407 := by decide +kernel

private theorem ok_root_2_3_2_b17_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.l.r.v).add T3_2.l.l.v).add T4_3.l.l.v).add T5_2.r.l.v) T1_6.r.l T2_11.l.r T3_2.l.l T4_3.l.l T5_2.r.l suffix1407 = some suffix1440 := by decide +kernel

private theorem ok_root_2_3_2_b17_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.l.r.v).add T3_2.l.l.v).add T4_3.l.l.v).add T5_2.r.r.v) T1_6.r.l T2_11.l.r T3_2.l.l T4_3.l.l T5_2.r.r suffix1440 = some suffix1441 := by decide +kernel

private theorem ok_root_2_3_2_b17_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.l.r.v).add T3_2.l.l.v).add T4_3.l.r.v).add T5_2.r.l.v) T1_6.r.l T2_11.l.r T3_2.l.l T4_3.l.r T5_2.r.l suffix1441 = some suffix1474 := by decide +kernel

private theorem ok_root_2_3_2_b17_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.l.r.v).add T3_2.l.l.v).add T4_3.l.r.v).add T5_2.r.r.v) T1_6.r.l T2_11.l.r T3_2.l.l T4_3.l.r T5_2.r.r suffix1474 = some suffix1507 := by decide +kernel

private theorem ok_root_2_3_2_b17_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.l.r.v).add T3_2.l.r.v).add T4_3.l.l.v).add T5_2.r.l.v) T1_6.r.l T2_11.l.r T3_2.l.r T4_3.l.l T5_2.r.l suffix1507 = some suffix1531 := by decide +kernel

private theorem ok_root_2_3_2_b17_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.l.r.v).add T3_2.l.r.v).add T4_3.l.l.v).add T5_2.r.r.v) T1_6.r.l T2_11.l.r T3_2.l.r T4_3.l.l T5_2.r.r suffix1531 = some suffix1532 := by decide +kernel

private theorem ok_root_2_3_2_b17_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.l.r.v).add T3_2.l.r.v).add T4_3.l.r.v).add T5_2.r.l.v) T1_6.r.l T2_11.l.r T3_2.l.r T4_3.l.r T5_2.r.l suffix1532 = some suffix1565 := by decide +kernel

private theorem ok_root_2_3_2_b17_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.l.r.v).add T3_2.l.r.v).add T4_3.l.r.v).add T5_2.r.r.v) T1_6.r.l T2_11.l.r T3_2.l.r T4_3.l.r T5_2.r.r suffix1565 = some suffix1598 := by decide +kernel

private theorem ok_root_2_3_2_b17_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.l.l.v).add T3_2.l.l.v).add T4_3.l.l.v).add T5_2.r.l.v) T1_6.r.r T2_11.l.l T3_2.l.l T4_3.l.l T5_2.r.l suffix1598 = some suffix1599 := by decide +kernel

private theorem ok_root_2_3_2_b17_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.l.l.v).add T3_2.l.l.v).add T4_3.l.l.v).add T5_2.r.r.v) T1_6.r.r T2_11.l.l T3_2.l.l T4_3.l.l T5_2.r.r suffix1599 = some suffix1600 := by decide +kernel

private theorem ok_root_2_3_2_b17_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.l.l.v).add T3_2.l.l.v).add T4_3.l.r.v).add T5_2.r.l.v) T1_6.r.r T2_11.l.l T3_2.l.l T4_3.l.r T5_2.r.l suffix1600 = some suffix1601 := by decide +kernel

private theorem ok_root_2_3_2_b17_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.l.l.v).add T3_2.l.l.v).add T4_3.l.r.v).add T5_2.r.r.v) T1_6.r.r T2_11.l.l T3_2.l.l T4_3.l.r T5_2.r.r suffix1601 = some suffix1615 := by decide +kernel

private theorem ok_root_2_3_2_b17_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.l.l.v).add T3_2.l.r.v).add T4_3.l.l.v).add T5_2.r.l.v) T1_6.r.r T2_11.l.l T3_2.l.r T4_3.l.l T5_2.r.l suffix1615 = some suffix1616 := by decide +kernel

private theorem ok_root_2_3_2_b17_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.l.l.v).add T3_2.l.r.v).add T4_3.l.l.v).add T5_2.r.r.v) T1_6.r.r T2_11.l.l T3_2.l.r T4_3.l.l T5_2.r.r suffix1616 = some suffix1617 := by decide +kernel

private theorem ok_root_2_3_2_b17_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.l.l.v).add T3_2.l.r.v).add T4_3.l.r.v).add T5_2.r.l.v) T1_6.r.r T2_11.l.l T3_2.l.r T4_3.l.r T5_2.r.l suffix1617 = some suffix1618 := by decide +kernel

private theorem ok_root_2_3_2_b17_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.l.l.v).add T3_2.l.r.v).add T4_3.l.r.v).add T5_2.r.r.v) T1_6.r.r T2_11.l.l T3_2.l.r T4_3.l.r T5_2.r.r suffix1618 = some suffix1631 := by decide +kernel

private theorem ok_root_2_3_2_b17_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.l.r.v).add T3_2.l.l.v).add T4_3.l.l.v).add T5_2.r.l.v) T1_6.r.r T2_11.l.r T3_2.l.l T4_3.l.l T5_2.r.l suffix1631 = some suffix1661 := by decide +kernel

private theorem ok_root_2_3_2_b17_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.l.r.v).add T3_2.l.l.v).add T4_3.l.l.v).add T5_2.r.r.v) T1_6.r.r T2_11.l.r T3_2.l.l T4_3.l.l T5_2.r.r suffix1661 = some suffix1675 := by decide +kernel

private theorem ok_root_2_3_2_b17_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.l.r.v).add T3_2.l.l.v).add T4_3.l.r.v).add T5_2.r.l.v) T1_6.r.r T2_11.l.r T3_2.l.l T4_3.l.r T5_2.r.l suffix1675 = some suffix1708 := by decide +kernel

private theorem ok_root_2_3_2_b17_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.l.r.v).add T3_2.l.l.v).add T4_3.l.r.v).add T5_2.r.r.v) T1_6.r.r T2_11.l.r T3_2.l.l T4_3.l.r T5_2.r.r suffix1708 = some suffix1740 := by decide +kernel

private theorem ok_root_2_3_2_b17_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.l.r.v).add T3_2.l.r.v).add T4_3.l.l.v).add T5_2.r.l.v) T1_6.r.r T2_11.l.r T3_2.l.r T4_3.l.l T5_2.r.l suffix1740 = some suffix1757 := by decide +kernel

private theorem ok_root_2_3_2_b17_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.l.r.v).add T3_2.l.r.v).add T4_3.l.l.v).add T5_2.r.r.v) T1_6.r.r T2_11.l.r T3_2.l.r T4_3.l.l T5_2.r.r suffix1757 = some suffix1758 := by decide +kernel

private theorem ok_root_2_3_2_b17_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.l.r.v).add T3_2.l.r.v).add T4_3.l.r.v).add T5_2.r.l.v) T1_6.r.r T2_11.l.r T3_2.l.r T4_3.l.r T5_2.r.l suffix1758 = some suffix1791 := by decide +kernel

private theorem ok_root_2_3_2_b17_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.l.r.v).add T3_2.l.r.v).add T4_3.l.r.v).add T5_2.r.r.v) T1_6.r.r T2_11.l.r T3_2.l.r T4_3.l.r T5_2.r.r suffix1791 = some suffix1824 := by decide +kernel

private theorem ok_root_2_3_2_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_11.l.v).add T3_2.l.v).add T4_3.l.v).add T5_2.r.v) T1_6.r T2_11.l T3_2.l T4_3.l T5_2.r suffix1280 = some suffix1824 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_6.r T2_11.l T3_2.l T4_3.l T5_2.r suffix1281 = some suffix1824
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1598)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1407)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1364)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1301)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1300)
            · exact ok_root_2_3_2_b17_b0
            · exact ok_root_2_3_2_b17_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1334)
            · exact ok_root_2_3_2_b17_b2
            · exact ok_root_2_3_2_b17_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1366)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1365)
            · exact ok_root_2_3_2_b17_b4
            · exact ok_root_2_3_2_b17_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1390)
            · exact ok_root_2_3_2_b17_b6
            · exact ok_root_2_3_2_b17_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1507)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1441)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1440)
            · exact ok_root_2_3_2_b17_b8
            · exact ok_root_2_3_2_b17_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1474)
            · exact ok_root_2_3_2_b17_b10
            · exact ok_root_2_3_2_b17_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1532)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1531)
            · exact ok_root_2_3_2_b17_b12
            · exact ok_root_2_3_2_b17_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1565)
            · exact ok_root_2_3_2_b17_b14
            · exact ok_root_2_3_2_b17_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1631)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1615)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1600)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1599)
            · exact ok_root_2_3_2_b17_b16
            · exact ok_root_2_3_2_b17_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1601)
            · exact ok_root_2_3_2_b17_b18
            · exact ok_root_2_3_2_b17_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1617)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1616)
            · exact ok_root_2_3_2_b17_b20
            · exact ok_root_2_3_2_b17_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1618)
            · exact ok_root_2_3_2_b17_b22
            · exact ok_root_2_3_2_b17_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1740)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1675)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1661)
            · exact ok_root_2_3_2_b17_b24
            · exact ok_root_2_3_2_b17_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1708)
            · exact ok_root_2_3_2_b17_b26
            · exact ok_root_2_3_2_b17_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1758)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1757)
            · exact ok_root_2_3_2_b17_b28
            · exact ok_root_2_3_2_b17_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1791)
            · exact ok_root_2_3_2_b17_b30
            · exact ok_root_2_3_2_b17_b31

private theorem ok_root_2_3_2_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_11.l.v).add T3_2.l.v).add T4_3.r.v).add T5_2.l.v) T1_6.r T2_11.l T3_2.l T4_3.r T5_2.l suffix1824 = some suffix1839 := by decide +kernel

private theorem ok_root_2_3_2_b19_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.l.l.v).add T3_2.l.l.v).add T4_3.r.l.v).add T5_2.r.l.v) T1_6.r.l T2_11.l.l T3_2.l.l T4_3.r.l T5_2.r.l suffix1840 = some suffix1864 := by decide +kernel

private theorem ok_root_2_3_2_b19_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.l.l.v).add T3_2.l.l.v).add T4_3.r.l.v).add T5_2.r.r.v) T1_6.r.l T2_11.l.l T3_2.l.l T4_3.r.l T5_2.r.r suffix1864 = some suffix1895 := by decide +kernel

private theorem ok_root_2_3_2_b19_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.l.l.v).add T3_2.l.l.v).add T4_3.r.r.v).add T5_2.r.l.v) T1_6.r.l T2_11.l.l T3_2.l.l T4_3.r.r T5_2.r.l suffix1895 = some suffix1896 := by decide +kernel

private theorem ok_root_2_3_2_b19_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.l.l.v).add T3_2.l.l.v).add T4_3.r.r.v).add T5_2.r.r.v) T1_6.r.l T2_11.l.l T3_2.l.l T4_3.r.r T5_2.r.r suffix1896 = some suffix1906 := by decide +kernel

private theorem ok_root_2_3_2_b19_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.l.l.v).add T3_2.l.r.v).add T4_3.r.l.v).add T5_2.r.l.v) T1_6.r.l T2_11.l.l T3_2.l.r T4_3.r.l T5_2.r.l suffix1906 = some suffix1937 := by decide +kernel

private theorem ok_root_2_3_2_b19_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.l.l.v).add T3_2.l.r.v).add T4_3.r.l.v).add T5_2.r.r.v) T1_6.r.l T2_11.l.l T3_2.l.r T4_3.r.l T5_2.r.r suffix1937 = some suffix1970 := by decide +kernel

private theorem ok_root_2_3_2_b19_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.l.l.v).add T3_2.l.r.v).add T4_3.r.r.v).add T5_2.r.l.v) T1_6.r.l T2_11.l.l T3_2.l.r T4_3.r.r T5_2.r.l suffix1970 = some suffix1971 := by decide +kernel

private theorem ok_root_2_3_2_b19_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.l.l.v).add T3_2.l.r.v).add T4_3.r.r.v).add T5_2.r.r.v) T1_6.r.l T2_11.l.l T3_2.l.r T4_3.r.r T5_2.r.r suffix1971 = some suffix1998 := by decide +kernel

private theorem ok_root_2_3_2_b19_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.l.r.v).add T3_2.l.l.v).add T4_3.r.l.v).add T5_2.r.l.v) T1_6.r.l T2_11.l.r T3_2.l.l T4_3.r.l T5_2.r.l suffix1998 = some suffix2030 := by decide +kernel

private theorem ok_root_2_3_2_b19_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.l.r.v).add T3_2.l.l.v).add T4_3.r.l.v).add T5_2.r.r.v) T1_6.r.l T2_11.l.r T3_2.l.l T4_3.r.l T5_2.r.r suffix2030 = some suffix2063 := by decide +kernel

private theorem ok_root_2_3_2_b19_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.l.r.v).add T3_2.l.l.v).add T4_3.r.r.v).add T5_2.r.l.v) T1_6.r.l T2_11.l.r T3_2.l.l T4_3.r.r T5_2.r.l suffix2063 = some suffix2064 := by decide +kernel

private theorem ok_root_2_3_2_b19_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.l.r.v).add T3_2.l.l.v).add T4_3.r.r.v).add T5_2.r.r.v) T1_6.r.l T2_11.l.r T3_2.l.l T4_3.r.r T5_2.r.r suffix2064 = some suffix2087 := by decide +kernel

private theorem ok_root_2_3_2_b19_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.l.r.v).add T3_2.l.r.v).add T4_3.r.l.v).add T5_2.r.l.v) T1_6.r.l T2_11.l.r T3_2.l.r T4_3.r.l T5_2.r.l suffix2087 = some suffix2120 := by decide +kernel

private theorem ok_root_2_3_2_b19_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.l.r.v).add T3_2.l.r.v).add T4_3.r.l.v).add T5_2.r.r.v) T1_6.r.l T2_11.l.r T3_2.l.r T4_3.r.l T5_2.r.r suffix2120 = some suffix2153 := by decide +kernel

private theorem ok_root_2_3_2_b19_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.l.r.v).add T3_2.l.r.v).add T4_3.r.r.v).add T5_2.r.l.v) T1_6.r.l T2_11.l.r T3_2.l.r T4_3.r.r T5_2.r.l suffix2153 = some suffix2154 := by decide +kernel

private theorem ok_root_2_3_2_b19_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.l.r.v).add T3_2.l.r.v).add T4_3.r.r.v).add T5_2.r.r.v) T1_6.r.l T2_11.l.r T3_2.l.r T4_3.r.r T5_2.r.r suffix2154 = some suffix2187 := by decide +kernel

private theorem ok_root_2_3_2_b19_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.l.l.v).add T3_2.l.l.v).add T4_3.r.l.v).add T5_2.r.l.v) T1_6.r.r T2_11.l.l T3_2.l.l T4_3.r.l T5_2.r.l suffix2187 = some suffix2188 := by decide +kernel

private theorem ok_root_2_3_2_b19_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.l.l.v).add T3_2.l.l.v).add T4_3.r.l.v).add T5_2.r.r.v) T1_6.r.r T2_11.l.l T3_2.l.l T4_3.r.l T5_2.r.r suffix2188 = some suffix2203 := by decide +kernel

private theorem ok_root_2_3_2_b19_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.l.l.v).add T3_2.l.l.v).add T4_3.r.r.v).add T5_2.r.l.v) T1_6.r.r T2_11.l.l T3_2.l.l T4_3.r.r T5_2.r.l suffix2203 = some suffix2204 := by decide +kernel

private theorem ok_root_2_3_2_b19_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.l.l.v).add T3_2.l.l.v).add T4_3.r.r.v).add T5_2.r.r.v) T1_6.r.r T2_11.l.l T3_2.l.l T4_3.r.r T5_2.r.r suffix2204 = some suffix2205 := by decide +kernel

private theorem ok_root_2_3_2_b19_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.l.l.v).add T3_2.l.r.v).add T4_3.r.l.v).add T5_2.r.l.v) T1_6.r.r T2_11.l.l T3_2.l.r T4_3.r.l T5_2.r.l suffix2205 = some suffix2206 := by decide +kernel

private theorem ok_root_2_3_2_b19_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.l.l.v).add T3_2.l.r.v).add T4_3.r.l.v).add T5_2.r.r.v) T1_6.r.r T2_11.l.l T3_2.l.r T4_3.r.l T5_2.r.r suffix2206 = some suffix2207 := by decide +kernel

private theorem ok_root_2_3_2_b19_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.l.l.v).add T3_2.l.r.v).add T4_3.r.r.v).add T5_2.r.l.v) T1_6.r.r T2_11.l.l T3_2.l.r T4_3.r.r T5_2.r.l suffix2207 = some suffix2208 := by decide +kernel

private theorem ok_root_2_3_2_b19_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.l.l.v).add T3_2.l.r.v).add T4_3.r.r.v).add T5_2.r.r.v) T1_6.r.r T2_11.l.l T3_2.l.r T4_3.r.r T5_2.r.r suffix2208 = some suffix2209 := by decide +kernel

private theorem ok_root_2_3_2_b19_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.l.r.v).add T3_2.l.l.v).add T4_3.r.l.v).add T5_2.r.l.v) T1_6.r.r T2_11.l.r T3_2.l.l T4_3.r.l T5_2.r.l suffix2209 = some suffix2236 := by decide +kernel

private theorem ok_root_2_3_2_b19_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.l.r.v).add T3_2.l.l.v).add T4_3.r.l.v).add T5_2.r.r.v) T1_6.r.r T2_11.l.r T3_2.l.l T4_3.r.l T5_2.r.r suffix2236 = some suffix2269 := by decide +kernel

private theorem ok_root_2_3_2_b19_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.l.r.v).add T3_2.l.l.v).add T4_3.r.r.v).add T5_2.r.l.v) T1_6.r.r T2_11.l.r T3_2.l.l T4_3.r.r T5_2.r.l suffix2269 = some suffix2270 := by decide +kernel

private theorem ok_root_2_3_2_b19_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.l.r.v).add T3_2.l.l.v).add T4_3.r.r.v).add T5_2.r.r.v) T1_6.r.r T2_11.l.r T3_2.l.l T4_3.r.r T5_2.r.r suffix2270 = some suffix2271 := by decide +kernel

private theorem ok_root_2_3_2_b19_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.l.r.v).add T3_2.l.r.v).add T4_3.r.l.v).add T5_2.r.l.v) T1_6.r.r T2_11.l.r T3_2.l.r T4_3.r.l T5_2.r.l suffix2271 = some suffix2304 := by decide +kernel

private theorem ok_root_2_3_2_b19_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.l.r.v).add T3_2.l.r.v).add T4_3.r.l.v).add T5_2.r.r.v) T1_6.r.r T2_11.l.r T3_2.l.r T4_3.r.l T5_2.r.r suffix2304 = some suffix2337 := by decide +kernel

private theorem ok_root_2_3_2_b19_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.l.r.v).add T3_2.l.r.v).add T4_3.r.r.v).add T5_2.r.l.v) T1_6.r.r T2_11.l.r T3_2.l.r T4_3.r.r T5_2.r.l suffix2337 = some suffix2363 := by decide +kernel

private theorem ok_root_2_3_2_b19_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.l.r.v).add T3_2.l.r.v).add T4_3.r.r.v).add T5_2.r.r.v) T1_6.r.r T2_11.l.r T3_2.l.r T4_3.r.r T5_2.r.r suffix2363 = some suffix2396 := by decide +kernel

private theorem ok_root_2_3_2_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_11.l.v).add T3_2.l.v).add T4_3.r.v).add T5_2.r.v) T1_6.r T2_11.l T3_2.l T4_3.r T5_2.r suffix1839 = some suffix2396 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_6.r T2_11.l T3_2.l T4_3.r T5_2.r suffix1840 = some suffix2396
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2187)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1998)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1906)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1895)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1864)
            · exact ok_root_2_3_2_b19_b0
            · exact ok_root_2_3_2_b19_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1896)
            · exact ok_root_2_3_2_b19_b2
            · exact ok_root_2_3_2_b19_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1970)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1937)
            · exact ok_root_2_3_2_b19_b4
            · exact ok_root_2_3_2_b19_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1971)
            · exact ok_root_2_3_2_b19_b6
            · exact ok_root_2_3_2_b19_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2087)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2063)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2030)
            · exact ok_root_2_3_2_b19_b8
            · exact ok_root_2_3_2_b19_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2064)
            · exact ok_root_2_3_2_b19_b10
            · exact ok_root_2_3_2_b19_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2153)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2120)
            · exact ok_root_2_3_2_b19_b12
            · exact ok_root_2_3_2_b19_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2154)
            · exact ok_root_2_3_2_b19_b14
            · exact ok_root_2_3_2_b19_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2209)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2205)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2203)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2188)
            · exact ok_root_2_3_2_b19_b16
            · exact ok_root_2_3_2_b19_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2204)
            · exact ok_root_2_3_2_b19_b18
            · exact ok_root_2_3_2_b19_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2207)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2206)
            · exact ok_root_2_3_2_b19_b20
            · exact ok_root_2_3_2_b19_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2208)
            · exact ok_root_2_3_2_b19_b22
            · exact ok_root_2_3_2_b19_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2271)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2269)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2236)
            · exact ok_root_2_3_2_b19_b24
            · exact ok_root_2_3_2_b19_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2270)
            · exact ok_root_2_3_2_b19_b26
            · exact ok_root_2_3_2_b19_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2337)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2304)
            · exact ok_root_2_3_2_b19_b28
            · exact ok_root_2_3_2_b19_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2363)
            · exact ok_root_2_3_2_b19_b30
            · exact ok_root_2_3_2_b19_b31

private theorem ok_root_2_3_2_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_11.l.v).add T3_2.r.v).add T4_3.l.v).add T5_2.l.v) T1_6.r T2_11.l T3_2.r T4_3.l T5_2.l suffix2396 = some suffix2411 := by decide +kernel

private theorem ok_root_2_3_2_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_11.l.v).add T3_2.r.v).add T4_3.l.v).add T5_2.r.v) T1_6.r T2_11.l T3_2.r T4_3.l T5_2.r suffix2411 = some suffix2520 := by decide +kernel

private theorem ok_root_2_3_2_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_11.l.v).add T3_2.r.v).add T4_3.r.v).add T5_2.l.v) T1_6.r T2_11.l T3_2.r T4_3.r T5_2.l suffix2520 = some suffix2535 := by decide +kernel

private theorem ok_root_2_3_2_b23_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.l.l.v).add T3_2.r.l.v).add T4_3.r.l.v).add T5_2.r.l.v) T1_6.r.l T2_11.l.l T3_2.r.l T4_3.r.l T5_2.r.l suffix2536 = some suffix2537 := by decide +kernel

private theorem ok_root_2_3_2_b23_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.l.l.v).add T3_2.r.l.v).add T4_3.r.l.v).add T5_2.r.r.v) T1_6.r.l T2_11.l.l T3_2.r.l T4_3.r.l T5_2.r.r suffix2537 = some suffix2538 := by decide +kernel

private theorem ok_root_2_3_2_b23_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.l.l.v).add T3_2.r.l.v).add T4_3.r.r.v).add T5_2.r.l.v) T1_6.r.l T2_11.l.l T3_2.r.l T4_3.r.r T5_2.r.l suffix2538 = some suffix2539 := by decide +kernel

private theorem ok_root_2_3_2_b23_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.l.l.v).add T3_2.r.l.v).add T4_3.r.r.v).add T5_2.r.r.v) T1_6.r.l T2_11.l.l T3_2.r.l T4_3.r.r T5_2.r.r suffix2539 = some suffix2540 := by decide +kernel

private theorem ok_root_2_3_2_b23_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.l.l.v).add T3_2.r.r.v).add T4_3.r.l.v).add T5_2.r.l.v) T1_6.r.l T2_11.l.l T3_2.r.r T4_3.r.l T5_2.r.l suffix2540 = some suffix2541 := by decide +kernel

private theorem ok_root_2_3_2_b23_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.l.l.v).add T3_2.r.r.v).add T4_3.r.l.v).add T5_2.r.r.v) T1_6.r.l T2_11.l.l T3_2.r.r T4_3.r.l T5_2.r.r suffix2541 = some suffix2542 := by decide +kernel

private theorem ok_root_2_3_2_b23_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.l.l.v).add T3_2.r.r.v).add T4_3.r.r.v).add T5_2.r.l.v) T1_6.r.l T2_11.l.l T3_2.r.r T4_3.r.r T5_2.r.l suffix2542 = some suffix2543 := by decide +kernel

private theorem ok_root_2_3_2_b23_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.l.l.v).add T3_2.r.r.v).add T4_3.r.r.v).add T5_2.r.r.v) T1_6.r.l T2_11.l.l T3_2.r.r T4_3.r.r T5_2.r.r suffix2543 = some suffix2544 := by decide +kernel

private theorem ok_root_2_3_2_b23_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.l.r.v).add T3_2.r.l.v).add T4_3.r.l.v).add T5_2.r.l.v) T1_6.r.l T2_11.l.r T3_2.r.l T4_3.r.l T5_2.r.l suffix2544 = some suffix2577 := by decide +kernel

private theorem ok_root_2_3_2_b23_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.l.r.v).add T3_2.r.l.v).add T4_3.r.l.v).add T5_2.r.r.v) T1_6.r.l T2_11.l.r T3_2.r.l T4_3.r.l T5_2.r.r suffix2577 = some suffix2610 := by decide +kernel

private theorem ok_root_2_3_2_b23_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.l.r.v).add T3_2.r.l.v).add T4_3.r.r.v).add T5_2.r.l.v) T1_6.r.l T2_11.l.r T3_2.r.l T4_3.r.r T5_2.r.l suffix2610 = some suffix2642 := by decide +kernel

private theorem ok_root_2_3_2_b23_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.l.r.v).add T3_2.r.l.v).add T4_3.r.r.v).add T5_2.r.r.v) T1_6.r.l T2_11.l.r T3_2.r.l T4_3.r.r T5_2.r.r suffix2642 = some suffix2675 := by decide +kernel

private theorem ok_root_2_3_2_b23_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.l.r.v).add T3_2.r.r.v).add T4_3.r.l.v).add T5_2.r.l.v) T1_6.r.l T2_11.l.r T3_2.r.r T4_3.r.l T5_2.r.l suffix2675 = some suffix2676 := by decide +kernel

private theorem ok_root_2_3_2_b23_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.l.r.v).add T3_2.r.r.v).add T4_3.r.l.v).add T5_2.r.r.v) T1_6.r.l T2_11.l.r T3_2.r.r T4_3.r.l T5_2.r.r suffix2676 = some suffix2706 := by decide +kernel

private theorem ok_root_2_3_2_b23_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.l.r.v).add T3_2.r.r.v).add T4_3.r.r.v).add T5_2.r.l.v) T1_6.r.l T2_11.l.r T3_2.r.r T4_3.r.r T5_2.r.l suffix2706 = some suffix2707 := by decide +kernel

private theorem ok_root_2_3_2_b23_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.l.r.v).add T3_2.r.r.v).add T4_3.r.r.v).add T5_2.r.r.v) T1_6.r.l T2_11.l.r T3_2.r.r T4_3.r.r T5_2.r.r suffix2707 = some suffix2740 := by decide +kernel

private theorem ok_root_2_3_2_b23_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.l.l.v).add T3_2.r.l.v).add T4_3.r.l.v).add T5_2.r.l.v) T1_6.r.r T2_11.l.l T3_2.r.l T4_3.r.l T5_2.r.l suffix2740 = some suffix2741 := by decide +kernel

private theorem ok_root_2_3_2_b23_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.l.l.v).add T3_2.r.l.v).add T4_3.r.l.v).add T5_2.r.r.v) T1_6.r.r T2_11.l.l T3_2.r.l T4_3.r.l T5_2.r.r suffix2741 = some suffix2742 := by decide +kernel

private theorem ok_root_2_3_2_b23_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.l.l.v).add T3_2.r.l.v).add T4_3.r.r.v).add T5_2.r.l.v) T1_6.r.r T2_11.l.l T3_2.r.l T4_3.r.r T5_2.r.l suffix2742 = some suffix2743 := by decide +kernel

private theorem ok_root_2_3_2_b23_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.l.l.v).add T3_2.r.l.v).add T4_3.r.r.v).add T5_2.r.r.v) T1_6.r.r T2_11.l.l T3_2.r.l T4_3.r.r T5_2.r.r suffix2743 = some suffix2744 := by decide +kernel

private theorem ok_root_2_3_2_b23_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.l.l.v).add T3_2.r.r.v).add T4_3.r.l.v).add T5_2.r.l.v) T1_6.r.r T2_11.l.l T3_2.r.r T4_3.r.l T5_2.r.l suffix2744 = some suffix2745 := by decide +kernel

private theorem ok_root_2_3_2_b23_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.l.l.v).add T3_2.r.r.v).add T4_3.r.l.v).add T5_2.r.r.v) T1_6.r.r T2_11.l.l T3_2.r.r T4_3.r.l T5_2.r.r suffix2745 = some suffix2746 := by decide +kernel

private theorem ok_root_2_3_2_b23_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.l.l.v).add T3_2.r.r.v).add T4_3.r.r.v).add T5_2.r.l.v) T1_6.r.r T2_11.l.l T3_2.r.r T4_3.r.r T5_2.r.l suffix2746 = some suffix2747 := by decide +kernel

private theorem ok_root_2_3_2_b23_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.l.l.v).add T3_2.r.r.v).add T4_3.r.r.v).add T5_2.r.r.v) T1_6.r.r T2_11.l.l T3_2.r.r T4_3.r.r T5_2.r.r suffix2747 = some suffix2748 := by decide +kernel

private theorem ok_root_2_3_2_b23_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.l.r.v).add T3_2.r.l.v).add T4_3.r.l.v).add T5_2.r.l.v) T1_6.r.r T2_11.l.r T3_2.r.l T4_3.r.l T5_2.r.l suffix2748 = some suffix2781 := by decide +kernel

private theorem ok_root_2_3_2_b23_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.l.r.v).add T3_2.r.l.v).add T4_3.r.l.v).add T5_2.r.r.v) T1_6.r.r T2_11.l.r T3_2.r.l T4_3.r.l T5_2.r.r suffix2781 = some suffix2814 := by decide +kernel

private theorem ok_root_2_3_2_b23_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.l.r.v).add T3_2.r.l.v).add T4_3.r.r.v).add T5_2.r.l.v) T1_6.r.r T2_11.l.r T3_2.r.l T4_3.r.r T5_2.r.l suffix2814 = some suffix2845 := by decide +kernel

private theorem ok_root_2_3_2_b23_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.l.r.v).add T3_2.r.l.v).add T4_3.r.r.v).add T5_2.r.r.v) T1_6.r.r T2_11.l.r T3_2.r.l T4_3.r.r T5_2.r.r suffix2845 = some suffix2878 := by decide +kernel

private theorem ok_root_2_3_2_b23_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.l.r.v).add T3_2.r.r.v).add T4_3.r.l.v).add T5_2.r.l.v) T1_6.r.r T2_11.l.r T3_2.r.r T4_3.r.l T5_2.r.l suffix2878 = some suffix2879 := by decide +kernel

private theorem ok_root_2_3_2_b23_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.l.r.v).add T3_2.r.r.v).add T4_3.r.l.v).add T5_2.r.r.v) T1_6.r.r T2_11.l.r T3_2.r.r T4_3.r.l T5_2.r.r suffix2879 = some suffix2880 := by decide +kernel

private theorem ok_root_2_3_2_b23_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.l.r.v).add T3_2.r.r.v).add T4_3.r.r.v).add T5_2.r.l.v) T1_6.r.r T2_11.l.r T3_2.r.r T4_3.r.r T5_2.r.l suffix2880 = some suffix2881 := by decide +kernel

private theorem ok_root_2_3_2_b23_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.l.r.v).add T3_2.r.r.v).add T4_3.r.r.v).add T5_2.r.r.v) T1_6.r.r T2_11.l.r T3_2.r.r T4_3.r.r T5_2.r.r suffix2881 = some suffix2914 := by decide +kernel

private theorem ok_root_2_3_2_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_11.l.v).add T3_2.r.v).add T4_3.r.v).add T5_2.r.v) T1_6.r T2_11.l T3_2.r T4_3.r T5_2.r suffix2535 = some suffix2914 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_6.r T2_11.l T3_2.r T4_3.r T5_2.r suffix2536 = some suffix2914
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2740)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2544)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2540)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2538)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2537)
            · exact ok_root_2_3_2_b23_b0
            · exact ok_root_2_3_2_b23_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2539)
            · exact ok_root_2_3_2_b23_b2
            · exact ok_root_2_3_2_b23_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2542)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2541)
            · exact ok_root_2_3_2_b23_b4
            · exact ok_root_2_3_2_b23_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2543)
            · exact ok_root_2_3_2_b23_b6
            · exact ok_root_2_3_2_b23_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2675)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2610)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2577)
            · exact ok_root_2_3_2_b23_b8
            · exact ok_root_2_3_2_b23_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2642)
            · exact ok_root_2_3_2_b23_b10
            · exact ok_root_2_3_2_b23_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2706)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2676)
            · exact ok_root_2_3_2_b23_b12
            · exact ok_root_2_3_2_b23_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2707)
            · exact ok_root_2_3_2_b23_b14
            · exact ok_root_2_3_2_b23_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2748)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2744)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2742)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2741)
            · exact ok_root_2_3_2_b23_b16
            · exact ok_root_2_3_2_b23_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2743)
            · exact ok_root_2_3_2_b23_b18
            · exact ok_root_2_3_2_b23_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2746)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2745)
            · exact ok_root_2_3_2_b23_b20
            · exact ok_root_2_3_2_b23_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2747)
            · exact ok_root_2_3_2_b23_b22
            · exact ok_root_2_3_2_b23_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2878)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2814)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2781)
            · exact ok_root_2_3_2_b23_b24
            · exact ok_root_2_3_2_b23_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2845)
            · exact ok_root_2_3_2_b23_b26
            · exact ok_root_2_3_2_b23_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2880)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2879)
            · exact ok_root_2_3_2_b23_b28
            · exact ok_root_2_3_2_b23_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2881)
            · exact ok_root_2_3_2_b23_b30
            · exact ok_root_2_3_2_b23_b31

private theorem ok_root_2_3_2_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_11.r.v).add T3_2.l.v).add T4_3.l.v).add T5_2.l.v) T1_6.r T2_11.r T3_2.l T4_3.l T5_2.l suffix2914 = some suffix3136 := by decide +kernel

private theorem ok_root_2_3_2_b25_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.r.l.v).add T3_2.l.l.v).add T4_3.l.l.v).add T5_2.r.l.v) T1_6.r.l T2_11.r.l T3_2.l.l T4_3.l.l T5_2.r.l suffix3137 = some suffix3161 := by decide +kernel

private theorem ok_root_2_3_2_b25_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.r.l.v).add T3_2.l.l.v).add T4_3.l.l.v).add T5_2.r.r.v) T1_6.r.l T2_11.r.l T3_2.l.l T4_3.l.l T5_2.r.r suffix3161 = some suffix3162 := by decide +kernel

private theorem ok_root_2_3_2_b25_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.r.l.v).add T3_2.l.l.v).add T4_3.l.r.v).add T5_2.r.l.v) T1_6.r.l T2_11.r.l T3_2.l.l T4_3.l.r T5_2.r.l suffix3162 = some suffix3194 := by decide +kernel

private theorem ok_root_2_3_2_b25_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.r.l.v).add T3_2.l.l.v).add T4_3.l.r.v).add T5_2.r.r.v) T1_6.r.l T2_11.r.l T3_2.l.l T4_3.l.r T5_2.r.r suffix3194 = some suffix3221 := by decide +kernel

private theorem ok_root_2_3_2_b25_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.r.l.v).add T3_2.l.r.v).add T4_3.l.l.v).add T5_2.r.l.v) T1_6.r.l T2_11.r.l T3_2.l.r T4_3.l.l T5_2.r.l suffix3221 = some suffix3252 := by decide +kernel

private theorem ok_root_2_3_2_b25_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.r.l.v).add T3_2.l.r.v).add T4_3.l.l.v).add T5_2.r.r.v) T1_6.r.l T2_11.r.l T3_2.l.r T4_3.l.l T5_2.r.r suffix3252 = some suffix3253 := by decide +kernel

private theorem ok_root_2_3_2_b25_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.r.l.v).add T3_2.l.r.v).add T4_3.l.r.v).add T5_2.r.l.v) T1_6.r.l T2_11.r.l T3_2.l.r T4_3.l.r T5_2.r.l suffix3253 = some suffix3286 := by decide +kernel

private theorem ok_root_2_3_2_b25_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.r.l.v).add T3_2.l.r.v).add T4_3.l.r.v).add T5_2.r.r.v) T1_6.r.l T2_11.r.l T3_2.l.r T4_3.l.r T5_2.r.r suffix3286 = some suffix3319 := by decide +kernel

private theorem ok_root_2_3_2_b25_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.r.r.v).add T3_2.l.l.v).add T4_3.l.l.v).add T5_2.r.l.v) T1_6.r.l T2_11.r.r T3_2.l.l T4_3.l.l T5_2.r.l suffix3319 = some suffix3320 := by decide +kernel

private theorem ok_root_2_3_2_b25_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.r.r.v).add T3_2.l.l.v).add T4_3.l.l.v).add T5_2.r.r.v) T1_6.r.l T2_11.r.r T3_2.l.l T4_3.l.l T5_2.r.r suffix3320 = some suffix3321 := by decide +kernel

private theorem ok_root_2_3_2_b25_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.r.r.v).add T3_2.l.l.v).add T4_3.l.r.v).add T5_2.r.l.v) T1_6.r.l T2_11.r.r T3_2.l.l T4_3.l.r T5_2.r.l suffix3321 = some suffix3322 := by decide +kernel

private theorem ok_root_2_3_2_b25_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.r.r.v).add T3_2.l.l.v).add T4_3.l.r.v).add T5_2.r.r.v) T1_6.r.l T2_11.r.r T3_2.l.l T4_3.l.r T5_2.r.r suffix3322 = some suffix3323 := by decide +kernel

private theorem ok_root_2_3_2_b25_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.r.r.v).add T3_2.l.r.v).add T4_3.l.l.v).add T5_2.r.l.v) T1_6.r.l T2_11.r.r T3_2.l.r T4_3.l.l T5_2.r.l suffix3323 = some suffix3324 := by decide +kernel

private theorem ok_root_2_3_2_b25_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.r.r.v).add T3_2.l.r.v).add T4_3.l.l.v).add T5_2.r.r.v) T1_6.r.l T2_11.r.r T3_2.l.r T4_3.l.l T5_2.r.r suffix3324 = some suffix3325 := by decide +kernel

private theorem ok_root_2_3_2_b25_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.r.r.v).add T3_2.l.r.v).add T4_3.l.r.v).add T5_2.r.l.v) T1_6.r.l T2_11.r.r T3_2.l.r T4_3.l.r T5_2.r.l suffix3325 = some suffix3353 := by decide +kernel

private theorem ok_root_2_3_2_b25_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.r.r.v).add T3_2.l.r.v).add T4_3.l.r.v).add T5_2.r.r.v) T1_6.r.l T2_11.r.r T3_2.l.r T4_3.l.r T5_2.r.r suffix3353 = some suffix3354 := by decide +kernel

private theorem ok_root_2_3_2_b25_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.r.l.v).add T3_2.l.l.v).add T4_3.l.l.v).add T5_2.r.l.v) T1_6.r.r T2_11.r.l T3_2.l.l T4_3.l.l T5_2.r.l suffix3354 = some suffix3385 := by decide +kernel

private theorem ok_root_2_3_2_b25_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.r.l.v).add T3_2.l.l.v).add T4_3.l.l.v).add T5_2.r.r.v) T1_6.r.r T2_11.r.l T3_2.l.l T4_3.l.l T5_2.r.r suffix3385 = some suffix3386 := by decide +kernel

private theorem ok_root_2_3_2_b25_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.r.l.v).add T3_2.l.l.v).add T4_3.l.r.v).add T5_2.r.l.v) T1_6.r.r T2_11.r.l T3_2.l.l T4_3.l.r T5_2.r.l suffix3386 = some suffix3419 := by decide +kernel

private theorem ok_root_2_3_2_b25_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.r.l.v).add T3_2.l.l.v).add T4_3.l.r.v).add T5_2.r.r.v) T1_6.r.r T2_11.r.l T3_2.l.l T4_3.l.r T5_2.r.r suffix3419 = some suffix3452 := by decide +kernel

private theorem ok_root_2_3_2_b25_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.r.l.v).add T3_2.l.r.v).add T4_3.l.l.v).add T5_2.r.l.v) T1_6.r.r T2_11.r.l T3_2.l.r T4_3.l.l T5_2.r.l suffix3452 = some suffix3485 := by decide +kernel

private theorem ok_root_2_3_2_b25_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.r.l.v).add T3_2.l.r.v).add T4_3.l.l.v).add T5_2.r.r.v) T1_6.r.r T2_11.r.l T3_2.l.r T4_3.l.l T5_2.r.r suffix3485 = some suffix3486 := by decide +kernel

private theorem ok_root_2_3_2_b25_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.r.l.v).add T3_2.l.r.v).add T4_3.l.r.v).add T5_2.r.l.v) T1_6.r.r T2_11.r.l T3_2.l.r T4_3.l.r T5_2.r.l suffix3486 = some suffix3519 := by decide +kernel

private theorem ok_root_2_3_2_b25_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.r.l.v).add T3_2.l.r.v).add T4_3.l.r.v).add T5_2.r.r.v) T1_6.r.r T2_11.r.l T3_2.l.r T4_3.l.r T5_2.r.r suffix3519 = some suffix3552 := by decide +kernel

private theorem ok_root_2_3_2_b25_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.r.r.v).add T3_2.l.l.v).add T4_3.l.l.v).add T5_2.r.l.v) T1_6.r.r T2_11.r.r T3_2.l.l T4_3.l.l T5_2.r.l suffix3552 = some suffix3553 := by decide +kernel

private theorem ok_root_2_3_2_b25_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.r.r.v).add T3_2.l.l.v).add T4_3.l.l.v).add T5_2.r.r.v) T1_6.r.r T2_11.r.r T3_2.l.l T4_3.l.l T5_2.r.r suffix3553 = some suffix3554 := by decide +kernel

private theorem ok_root_2_3_2_b25_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.r.r.v).add T3_2.l.l.v).add T4_3.l.r.v).add T5_2.r.l.v) T1_6.r.r T2_11.r.r T3_2.l.l T4_3.l.r T5_2.r.l suffix3554 = some suffix3555 := by decide +kernel

private theorem ok_root_2_3_2_b25_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.r.r.v).add T3_2.l.l.v).add T4_3.l.r.v).add T5_2.r.r.v) T1_6.r.r T2_11.r.r T3_2.l.l T4_3.l.r T5_2.r.r suffix3555 = some suffix3556 := by decide +kernel

private theorem ok_root_2_3_2_b25_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.r.r.v).add T3_2.l.r.v).add T4_3.l.l.v).add T5_2.r.l.v) T1_6.r.r T2_11.r.r T3_2.l.r T4_3.l.l T5_2.r.l suffix3556 = some suffix3583 := by decide +kernel

private theorem ok_root_2_3_2_b25_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.r.r.v).add T3_2.l.r.v).add T4_3.l.l.v).add T5_2.r.r.v) T1_6.r.r T2_11.r.r T3_2.l.r T4_3.l.l T5_2.r.r suffix3583 = some suffix3584 := by decide +kernel

private theorem ok_root_2_3_2_b25_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.r.r.v).add T3_2.l.r.v).add T4_3.l.r.v).add T5_2.r.l.v) T1_6.r.r T2_11.r.r T3_2.l.r T4_3.l.r T5_2.r.l suffix3584 = some suffix3617 := by decide +kernel

private theorem ok_root_2_3_2_b25_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.r.r.v).add T3_2.l.r.v).add T4_3.l.r.v).add T5_2.r.r.v) T1_6.r.r T2_11.r.r T3_2.l.r T4_3.l.r T5_2.r.r suffix3617 = some suffix3650 := by decide +kernel

private theorem ok_root_2_3_2_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_11.r.v).add T3_2.l.v).add T4_3.l.v).add T5_2.r.v) T1_6.r T2_11.r T3_2.l T4_3.l T5_2.r suffix3136 = some suffix3650 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_6.r T2_11.r T3_2.l T4_3.l T5_2.r suffix3137 = some suffix3650
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3354)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3319)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3221)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3162)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3161)
            · exact ok_root_2_3_2_b25_b0
            · exact ok_root_2_3_2_b25_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3194)
            · exact ok_root_2_3_2_b25_b2
            · exact ok_root_2_3_2_b25_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3253)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3252)
            · exact ok_root_2_3_2_b25_b4
            · exact ok_root_2_3_2_b25_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3286)
            · exact ok_root_2_3_2_b25_b6
            · exact ok_root_2_3_2_b25_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3323)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3321)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3320)
            · exact ok_root_2_3_2_b25_b8
            · exact ok_root_2_3_2_b25_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3322)
            · exact ok_root_2_3_2_b25_b10
            · exact ok_root_2_3_2_b25_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3325)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3324)
            · exact ok_root_2_3_2_b25_b12
            · exact ok_root_2_3_2_b25_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3353)
            · exact ok_root_2_3_2_b25_b14
            · exact ok_root_2_3_2_b25_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3552)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3452)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3386)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3385)
            · exact ok_root_2_3_2_b25_b16
            · exact ok_root_2_3_2_b25_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3419)
            · exact ok_root_2_3_2_b25_b18
            · exact ok_root_2_3_2_b25_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3486)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3485)
            · exact ok_root_2_3_2_b25_b20
            · exact ok_root_2_3_2_b25_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3519)
            · exact ok_root_2_3_2_b25_b22
            · exact ok_root_2_3_2_b25_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3556)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3554)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3553)
            · exact ok_root_2_3_2_b25_b24
            · exact ok_root_2_3_2_b25_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3555)
            · exact ok_root_2_3_2_b25_b26
            · exact ok_root_2_3_2_b25_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3584)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3583)
            · exact ok_root_2_3_2_b25_b28
            · exact ok_root_2_3_2_b25_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3617)
            · exact ok_root_2_3_2_b25_b30
            · exact ok_root_2_3_2_b25_b31

private theorem ok_root_2_3_2_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_11.r.v).add T3_2.l.v).add T4_3.r.v).add T5_2.l.v) T1_6.r T2_11.r T3_2.l T4_3.r T5_2.l suffix3650 = some suffix3666 := by decide +kernel

private theorem ok_root_2_3_2_b27_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.r.l.v).add T3_2.l.l.v).add T4_3.r.l.v).add T5_2.r.l.v) T1_6.r.l T2_11.r.l T3_2.l.l T4_3.r.l T5_2.r.l suffix3667 = some suffix3689 := by decide +kernel

private theorem ok_root_2_3_2_b27_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.r.l.v).add T3_2.l.l.v).add T4_3.r.l.v).add T5_2.r.r.v) T1_6.r.l T2_11.r.l T3_2.l.l T4_3.r.l T5_2.r.r suffix3689 = some suffix3715 := by decide +kernel

private theorem ok_root_2_3_2_b27_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.r.l.v).add T3_2.l.l.v).add T4_3.r.r.v).add T5_2.r.l.v) T1_6.r.l T2_11.r.l T3_2.l.l T4_3.r.r T5_2.r.l suffix3715 = some suffix3716 := by decide +kernel

private theorem ok_root_2_3_2_b27_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.r.l.v).add T3_2.l.l.v).add T4_3.r.r.v).add T5_2.r.r.v) T1_6.r.l T2_11.r.l T3_2.l.l T4_3.r.r T5_2.r.r suffix3716 = some suffix3717 := by decide +kernel

private theorem ok_root_2_3_2_b27_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.r.l.v).add T3_2.l.r.v).add T4_3.r.l.v).add T5_2.r.l.v) T1_6.r.l T2_11.r.l T3_2.l.r T4_3.r.l T5_2.r.l suffix3717 = some suffix3750 := by decide +kernel

private theorem ok_root_2_3_2_b27_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.r.l.v).add T3_2.l.r.v).add T4_3.r.l.v).add T5_2.r.r.v) T1_6.r.l T2_11.r.l T3_2.l.r T4_3.r.l T5_2.r.r suffix3750 = some suffix3783 := by decide +kernel

private theorem ok_root_2_3_2_b27_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.r.l.v).add T3_2.l.r.v).add T4_3.r.r.v).add T5_2.r.l.v) T1_6.r.l T2_11.r.l T3_2.l.r T4_3.r.r T5_2.r.l suffix3783 = some suffix3784 := by decide +kernel

private theorem ok_root_2_3_2_b27_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.r.l.v).add T3_2.l.r.v).add T4_3.r.r.v).add T5_2.r.r.v) T1_6.r.l T2_11.r.l T3_2.l.r T4_3.r.r T5_2.r.r suffix3784 = some suffix3817 := by decide +kernel

private theorem ok_root_2_3_2_b27_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.r.r.v).add T3_2.l.l.v).add T4_3.r.l.v).add T5_2.r.l.v) T1_6.r.l T2_11.r.r T3_2.l.l T4_3.r.l T5_2.r.l suffix3817 = some suffix3818 := by decide +kernel

private theorem ok_root_2_3_2_b27_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.r.r.v).add T3_2.l.l.v).add T4_3.r.l.v).add T5_2.r.r.v) T1_6.r.l T2_11.r.r T3_2.l.l T4_3.r.l T5_2.r.r suffix3818 = some suffix3819 := by decide +kernel

private theorem ok_root_2_3_2_b27_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.r.r.v).add T3_2.l.l.v).add T4_3.r.r.v).add T5_2.r.l.v) T1_6.r.l T2_11.r.r T3_2.l.l T4_3.r.r T5_2.r.l suffix3819 = some suffix3819 := by decide +kernel

private theorem ok_root_2_3_2_b27_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.r.r.v).add T3_2.l.l.v).add T4_3.r.r.v).add T5_2.r.r.v) T1_6.r.l T2_11.r.r T3_2.l.l T4_3.r.r T5_2.r.r suffix3819 = some suffix3820 := by decide +kernel

private theorem ok_root_2_3_2_b27_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.r.r.v).add T3_2.l.r.v).add T4_3.r.l.v).add T5_2.r.l.v) T1_6.r.l T2_11.r.r T3_2.l.r T4_3.r.l T5_2.r.l suffix3820 = some suffix3850 := by decide +kernel

private theorem ok_root_2_3_2_b27_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.r.r.v).add T3_2.l.r.v).add T4_3.r.l.v).add T5_2.r.r.v) T1_6.r.l T2_11.r.r T3_2.l.r T4_3.r.l T5_2.r.r suffix3850 = some suffix3880 := by decide +kernel

private theorem ok_root_2_3_2_b27_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.r.r.v).add T3_2.l.r.v).add T4_3.r.r.v).add T5_2.r.l.v) T1_6.r.l T2_11.r.r T3_2.l.r T4_3.r.r T5_2.r.l suffix3880 = some suffix3881 := by decide +kernel

private theorem ok_root_2_3_2_b27_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.r.r.v).add T3_2.l.r.v).add T4_3.r.r.v).add T5_2.r.r.v) T1_6.r.l T2_11.r.r T3_2.l.r T4_3.r.r T5_2.r.r suffix3881 = some suffix3882 := by decide +kernel

private theorem ok_root_2_3_2_b27_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.r.l.v).add T3_2.l.l.v).add T4_3.r.l.v).add T5_2.r.l.v) T1_6.r.r T2_11.r.l T3_2.l.l T4_3.r.l T5_2.r.l suffix3882 = some suffix3908 := by decide +kernel

private theorem ok_root_2_3_2_b27_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.r.l.v).add T3_2.l.l.v).add T4_3.r.l.v).add T5_2.r.r.v) T1_6.r.r T2_11.r.l T3_2.l.l T4_3.r.l T5_2.r.r suffix3908 = some suffix3938 := by decide +kernel

private theorem ok_root_2_3_2_b27_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.r.l.v).add T3_2.l.l.v).add T4_3.r.r.v).add T5_2.r.l.v) T1_6.r.r T2_11.r.l T3_2.l.l T4_3.r.r T5_2.r.l suffix3938 = some suffix3939 := by decide +kernel

private theorem ok_root_2_3_2_b27_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.r.l.v).add T3_2.l.l.v).add T4_3.r.r.v).add T5_2.r.r.v) T1_6.r.r T2_11.r.l T3_2.l.l T4_3.r.r T5_2.r.r suffix3939 = some suffix3940 := by decide +kernel

private theorem ok_root_2_3_2_b27_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.r.l.v).add T3_2.l.r.v).add T4_3.r.l.v).add T5_2.r.l.v) T1_6.r.r T2_11.r.l T3_2.l.r T4_3.r.l T5_2.r.l suffix3940 = some suffix3973 := by decide +kernel

private theorem ok_root_2_3_2_b27_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.r.l.v).add T3_2.l.r.v).add T4_3.r.l.v).add T5_2.r.r.v) T1_6.r.r T2_11.r.l T3_2.l.r T4_3.r.l T5_2.r.r suffix3973 = some suffix4006 := by decide +kernel

private theorem ok_root_2_3_2_b27_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.r.l.v).add T3_2.l.r.v).add T4_3.r.r.v).add T5_2.r.l.v) T1_6.r.r T2_11.r.l T3_2.l.r T4_3.r.r T5_2.r.l suffix4006 = some suffix4036 := by decide +kernel

private theorem ok_root_2_3_2_b27_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.r.l.v).add T3_2.l.r.v).add T4_3.r.r.v).add T5_2.r.r.v) T1_6.r.r T2_11.r.l T3_2.l.r T4_3.r.r T5_2.r.r suffix4036 = some suffix4069 := by decide +kernel

private theorem ok_root_2_3_2_b27_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.r.r.v).add T3_2.l.l.v).add T4_3.r.l.v).add T5_2.r.l.v) T1_6.r.r T2_11.r.r T3_2.l.l T4_3.r.l T5_2.r.l suffix4069 = some suffix4070 := by decide +kernel

private theorem ok_root_2_3_2_b27_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.r.r.v).add T3_2.l.l.v).add T4_3.r.l.v).add T5_2.r.r.v) T1_6.r.r T2_11.r.r T3_2.l.l T4_3.r.l T5_2.r.r suffix4070 = some suffix4071 := by decide +kernel

private theorem ok_root_2_3_2_b27_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.r.r.v).add T3_2.l.l.v).add T4_3.r.r.v).add T5_2.r.l.v) T1_6.r.r T2_11.r.r T3_2.l.l T4_3.r.r T5_2.r.l suffix4071 = some suffix4072 := by decide +kernel

private theorem ok_root_2_3_2_b27_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.r.r.v).add T3_2.l.l.v).add T4_3.r.r.v).add T5_2.r.r.v) T1_6.r.r T2_11.r.r T3_2.l.l T4_3.r.r T5_2.r.r suffix4072 = some suffix4073 := by decide +kernel

private theorem ok_root_2_3_2_b27_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.r.r.v).add T3_2.l.r.v).add T4_3.r.l.v).add T5_2.r.l.v) T1_6.r.r T2_11.r.r T3_2.l.r T4_3.r.l T5_2.r.l suffix4073 = some suffix4106 := by decide +kernel

private theorem ok_root_2_3_2_b27_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.r.r.v).add T3_2.l.r.v).add T4_3.r.l.v).add T5_2.r.r.v) T1_6.r.r T2_11.r.r T3_2.l.r T4_3.r.l T5_2.r.r suffix4106 = some suffix4139 := by decide +kernel

private theorem ok_root_2_3_2_b27_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.r.r.v).add T3_2.l.r.v).add T4_3.r.r.v).add T5_2.r.l.v) T1_6.r.r T2_11.r.r T3_2.l.r T4_3.r.r T5_2.r.l suffix4139 = some suffix4140 := by decide +kernel

private theorem ok_root_2_3_2_b27_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.r.r.v).add T3_2.l.r.v).add T4_3.r.r.v).add T5_2.r.r.v) T1_6.r.r T2_11.r.r T3_2.l.r T4_3.r.r T5_2.r.r suffix4140 = some suffix4172 := by decide +kernel

private theorem ok_root_2_3_2_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_11.r.v).add T3_2.l.v).add T4_3.r.v).add T5_2.r.v) T1_6.r T2_11.r T3_2.l T4_3.r T5_2.r suffix3666 = some suffix4172 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_6.r T2_11.r T3_2.l T4_3.r T5_2.r suffix3667 = some suffix4172
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3882)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3817)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3717)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3715)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3689)
            · exact ok_root_2_3_2_b27_b0
            · exact ok_root_2_3_2_b27_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3716)
            · exact ok_root_2_3_2_b27_b2
            · exact ok_root_2_3_2_b27_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3783)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3750)
            · exact ok_root_2_3_2_b27_b4
            · exact ok_root_2_3_2_b27_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3784)
            · exact ok_root_2_3_2_b27_b6
            · exact ok_root_2_3_2_b27_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3820)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3819)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3818)
            · exact ok_root_2_3_2_b27_b8
            · exact ok_root_2_3_2_b27_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3819)
            · exact ok_root_2_3_2_b27_b10
            · exact ok_root_2_3_2_b27_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3880)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3850)
            · exact ok_root_2_3_2_b27_b12
            · exact ok_root_2_3_2_b27_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3881)
            · exact ok_root_2_3_2_b27_b14
            · exact ok_root_2_3_2_b27_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4069)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3940)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3938)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3908)
            · exact ok_root_2_3_2_b27_b16
            · exact ok_root_2_3_2_b27_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3939)
            · exact ok_root_2_3_2_b27_b18
            · exact ok_root_2_3_2_b27_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4006)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3973)
            · exact ok_root_2_3_2_b27_b20
            · exact ok_root_2_3_2_b27_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4036)
            · exact ok_root_2_3_2_b27_b22
            · exact ok_root_2_3_2_b27_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4073)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4071)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4070)
            · exact ok_root_2_3_2_b27_b24
            · exact ok_root_2_3_2_b27_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4072)
            · exact ok_root_2_3_2_b27_b26
            · exact ok_root_2_3_2_b27_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4139)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4106)
            · exact ok_root_2_3_2_b27_b28
            · exact ok_root_2_3_2_b27_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4140)
            · exact ok_root_2_3_2_b27_b30
            · exact ok_root_2_3_2_b27_b31

private theorem ok_root_2_3_2_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_11.r.v).add T3_2.r.v).add T4_3.l.v).add T5_2.l.v) T1_6.r T2_11.r T3_2.r T4_3.l T5_2.l suffix4172 = some suffix4269 := by decide +kernel

private theorem ok_root_2_3_2_b29_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.r.l.v).add T3_2.r.l.v).add T4_3.l.l.v).add T5_2.r.l.v) T1_6.r.l T2_11.r.l T3_2.r.l T4_3.l.l T5_2.r.l suffix4270 = some suffix4271 := by decide +kernel

private theorem ok_root_2_3_2_b29_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.r.l.v).add T3_2.r.l.v).add T4_3.l.l.v).add T5_2.r.r.v) T1_6.r.l T2_11.r.l T3_2.r.l T4_3.l.l T5_2.r.r suffix4271 = some suffix4272 := by decide +kernel

private theorem ok_root_2_3_2_b29_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.r.l.v).add T3_2.r.l.v).add T4_3.l.r.v).add T5_2.r.l.v) T1_6.r.l T2_11.r.l T3_2.r.l T4_3.l.r T5_2.r.l suffix4272 = some suffix4305 := by decide +kernel

private theorem ok_root_2_3_2_b29_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.r.l.v).add T3_2.r.l.v).add T4_3.l.r.v).add T5_2.r.r.v) T1_6.r.l T2_11.r.l T3_2.r.l T4_3.l.r T5_2.r.r suffix4305 = some suffix4338 := by decide +kernel

private theorem ok_root_2_3_2_b29_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.r.l.v).add T3_2.r.r.v).add T4_3.l.l.v).add T5_2.r.l.v) T1_6.r.l T2_11.r.l T3_2.r.r T4_3.l.l T5_2.r.l suffix4338 = some suffix4339 := by decide +kernel

private theorem ok_root_2_3_2_b29_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.r.l.v).add T3_2.r.r.v).add T4_3.l.l.v).add T5_2.r.r.v) T1_6.r.l T2_11.r.l T3_2.r.r T4_3.l.l T5_2.r.r suffix4339 = some suffix4340 := by decide +kernel

private theorem ok_root_2_3_2_b29_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.r.l.v).add T3_2.r.r.v).add T4_3.l.r.v).add T5_2.r.l.v) T1_6.r.l T2_11.r.l T3_2.r.r T4_3.l.r T5_2.r.l suffix4340 = some suffix4341 := by decide +kernel

private theorem ok_root_2_3_2_b29_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.r.l.v).add T3_2.r.r.v).add T4_3.l.r.v).add T5_2.r.r.v) T1_6.r.l T2_11.r.l T3_2.r.r T4_3.l.r T5_2.r.r suffix4341 = some suffix4342 := by decide +kernel

private theorem ok_root_2_3_2_b29_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.r.r.v).add T3_2.r.l.v).add T4_3.l.l.v).add T5_2.r.l.v) T1_6.r.l T2_11.r.r T3_2.r.l T4_3.l.l T5_2.r.l suffix4342 = some suffix4343 := by decide +kernel

private theorem ok_root_2_3_2_b29_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.r.r.v).add T3_2.r.l.v).add T4_3.l.l.v).add T5_2.r.r.v) T1_6.r.l T2_11.r.r T3_2.r.l T4_3.l.l T5_2.r.r suffix4343 = some suffix4344 := by decide +kernel

private theorem ok_root_2_3_2_b29_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.r.r.v).add T3_2.r.l.v).add T4_3.l.r.v).add T5_2.r.l.v) T1_6.r.l T2_11.r.r T3_2.r.l T4_3.l.r T5_2.r.l suffix4344 = some suffix4376 := by decide +kernel

private theorem ok_root_2_3_2_b29_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.r.r.v).add T3_2.r.l.v).add T4_3.l.r.v).add T5_2.r.r.v) T1_6.r.l T2_11.r.r T3_2.r.l T4_3.l.r T5_2.r.r suffix4376 = some suffix4407 := by decide +kernel

private theorem ok_root_2_3_2_b29_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.r.r.v).add T3_2.r.r.v).add T4_3.l.l.v).add T5_2.r.l.v) T1_6.r.l T2_11.r.r T3_2.r.r T4_3.l.l T5_2.r.l suffix4407 = some suffix4408 := by decide +kernel

private theorem ok_root_2_3_2_b29_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.r.r.v).add T3_2.r.r.v).add T4_3.l.l.v).add T5_2.r.r.v) T1_6.r.l T2_11.r.r T3_2.r.r T4_3.l.l T5_2.r.r suffix4408 = some suffix4409 := by decide +kernel

private theorem ok_root_2_3_2_b29_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.r.r.v).add T3_2.r.r.v).add T4_3.l.r.v).add T5_2.r.l.v) T1_6.r.l T2_11.r.r T3_2.r.r T4_3.l.r T5_2.r.l suffix4409 = some suffix4410 := by decide +kernel

private theorem ok_root_2_3_2_b29_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.r.r.v).add T3_2.r.r.v).add T4_3.l.r.v).add T5_2.r.r.v) T1_6.r.l T2_11.r.r T3_2.r.r T4_3.l.r T5_2.r.r suffix4410 = some suffix4411 := by decide +kernel

private theorem ok_root_2_3_2_b29_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.r.l.v).add T3_2.r.l.v).add T4_3.l.l.v).add T5_2.r.l.v) T1_6.r.r T2_11.r.l T3_2.r.l T4_3.l.l T5_2.r.l suffix4411 = some suffix4412 := by decide +kernel

private theorem ok_root_2_3_2_b29_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.r.l.v).add T3_2.r.l.v).add T4_3.l.l.v).add T5_2.r.r.v) T1_6.r.r T2_11.r.l T3_2.r.l T4_3.l.l T5_2.r.r suffix4412 = some suffix4413 := by decide +kernel

private theorem ok_root_2_3_2_b29_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.r.l.v).add T3_2.r.l.v).add T4_3.l.r.v).add T5_2.r.l.v) T1_6.r.r T2_11.r.l T3_2.r.l T4_3.l.r T5_2.r.l suffix4413 = some suffix4446 := by decide +kernel

private theorem ok_root_2_3_2_b29_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.r.l.v).add T3_2.r.l.v).add T4_3.l.r.v).add T5_2.r.r.v) T1_6.r.r T2_11.r.l T3_2.r.l T4_3.l.r T5_2.r.r suffix4446 = some suffix4479 := by decide +kernel

private theorem ok_root_2_3_2_b29_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.r.l.v).add T3_2.r.r.v).add T4_3.l.l.v).add T5_2.r.l.v) T1_6.r.r T2_11.r.l T3_2.r.r T4_3.l.l T5_2.r.l suffix4479 = some suffix4480 := by decide +kernel

private theorem ok_root_2_3_2_b29_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.r.l.v).add T3_2.r.r.v).add T4_3.l.l.v).add T5_2.r.r.v) T1_6.r.r T2_11.r.l T3_2.r.r T4_3.l.l T5_2.r.r suffix4480 = some suffix4481 := by decide +kernel

private theorem ok_root_2_3_2_b29_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.r.l.v).add T3_2.r.r.v).add T4_3.l.r.v).add T5_2.r.l.v) T1_6.r.r T2_11.r.l T3_2.r.r T4_3.l.r T5_2.r.l suffix4481 = some suffix4482 := by decide +kernel

private theorem ok_root_2_3_2_b29_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.r.l.v).add T3_2.r.r.v).add T4_3.l.r.v).add T5_2.r.r.v) T1_6.r.r T2_11.r.l T3_2.r.r T4_3.l.r T5_2.r.r suffix4482 = some suffix4483 := by decide +kernel

private theorem ok_root_2_3_2_b29_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.r.r.v).add T3_2.r.l.v).add T4_3.l.l.v).add T5_2.r.l.v) T1_6.r.r T2_11.r.r T3_2.r.l T4_3.l.l T5_2.r.l suffix4483 = some suffix4484 := by decide +kernel

private theorem ok_root_2_3_2_b29_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.r.r.v).add T3_2.r.l.v).add T4_3.l.l.v).add T5_2.r.r.v) T1_6.r.r T2_11.r.r T3_2.r.l T4_3.l.l T5_2.r.r suffix4484 = some suffix4485 := by decide +kernel

private theorem ok_root_2_3_2_b29_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.r.r.v).add T3_2.r.l.v).add T4_3.l.r.v).add T5_2.r.l.v) T1_6.r.r T2_11.r.r T3_2.r.l T4_3.l.r T5_2.r.l suffix4485 = some suffix4518 := by decide +kernel

private theorem ok_root_2_3_2_b29_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.r.r.v).add T3_2.r.l.v).add T4_3.l.r.v).add T5_2.r.r.v) T1_6.r.r T2_11.r.r T3_2.r.l T4_3.l.r T5_2.r.r suffix4518 = some suffix4551 := by decide +kernel

private theorem ok_root_2_3_2_b29_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.r.r.v).add T3_2.r.r.v).add T4_3.l.l.v).add T5_2.r.l.v) T1_6.r.r T2_11.r.r T3_2.r.r T4_3.l.l T5_2.r.l suffix4551 = some suffix4552 := by decide +kernel

private theorem ok_root_2_3_2_b29_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.r.r.v).add T3_2.r.r.v).add T4_3.l.l.v).add T5_2.r.r.v) T1_6.r.r T2_11.r.r T3_2.r.r T4_3.l.l T5_2.r.r suffix4552 = some suffix4553 := by decide +kernel

private theorem ok_root_2_3_2_b29_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.r.r.v).add T3_2.r.r.v).add T4_3.l.r.v).add T5_2.r.l.v) T1_6.r.r T2_11.r.r T3_2.r.r T4_3.l.r T5_2.r.l suffix4553 = some suffix4586 := by decide +kernel

private theorem ok_root_2_3_2_b29_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.r.r.v).add T3_2.r.r.v).add T4_3.l.r.v).add T5_2.r.r.v) T1_6.r.r T2_11.r.r T3_2.r.r T4_3.l.r T5_2.r.r suffix4586 = some suffix4619 := by decide +kernel

private theorem ok_root_2_3_2_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_11.r.v).add T3_2.r.v).add T4_3.l.v).add T5_2.r.v) T1_6.r T2_11.r T3_2.r T4_3.l T5_2.r suffix4269 = some suffix4619 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_6.r T2_11.r T3_2.r T4_3.l T5_2.r suffix4270 = some suffix4619
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4411)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4342)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4338)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4272)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4271)
            · exact ok_root_2_3_2_b29_b0
            · exact ok_root_2_3_2_b29_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4305)
            · exact ok_root_2_3_2_b29_b2
            · exact ok_root_2_3_2_b29_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4340)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4339)
            · exact ok_root_2_3_2_b29_b4
            · exact ok_root_2_3_2_b29_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4341)
            · exact ok_root_2_3_2_b29_b6
            · exact ok_root_2_3_2_b29_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4407)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4344)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4343)
            · exact ok_root_2_3_2_b29_b8
            · exact ok_root_2_3_2_b29_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4376)
            · exact ok_root_2_3_2_b29_b10
            · exact ok_root_2_3_2_b29_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4409)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4408)
            · exact ok_root_2_3_2_b29_b12
            · exact ok_root_2_3_2_b29_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4410)
            · exact ok_root_2_3_2_b29_b14
            · exact ok_root_2_3_2_b29_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4483)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4479)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4413)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4412)
            · exact ok_root_2_3_2_b29_b16
            · exact ok_root_2_3_2_b29_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4446)
            · exact ok_root_2_3_2_b29_b18
            · exact ok_root_2_3_2_b29_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4481)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4480)
            · exact ok_root_2_3_2_b29_b20
            · exact ok_root_2_3_2_b29_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4482)
            · exact ok_root_2_3_2_b29_b22
            · exact ok_root_2_3_2_b29_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4551)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4485)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4484)
            · exact ok_root_2_3_2_b29_b24
            · exact ok_root_2_3_2_b29_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4518)
            · exact ok_root_2_3_2_b29_b26
            · exact ok_root_2_3_2_b29_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4553)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4552)
            · exact ok_root_2_3_2_b29_b28
            · exact ok_root_2_3_2_b29_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4586)
            · exact ok_root_2_3_2_b29_b30
            · exact ok_root_2_3_2_b29_b31

private theorem ok_root_2_3_2_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_11.r.v).add T3_2.r.v).add T4_3.r.v).add T5_2.l.v) T1_6.r T2_11.r T3_2.r T4_3.r T5_2.l suffix4619 = some suffix4645 := by decide +kernel

private theorem ok_root_2_3_2_b31_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.r.l.v).add T3_2.r.l.v).add T4_3.r.l.v).add T5_2.r.l.v) T1_6.r.l T2_11.r.l T3_2.r.l T4_3.r.l T5_2.r.l suffix4646 = some suffix4679 := by decide +kernel

private theorem ok_root_2_3_2_b31_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.r.l.v).add T3_2.r.l.v).add T4_3.r.l.v).add T5_2.r.r.v) T1_6.r.l T2_11.r.l T3_2.r.l T4_3.r.l T5_2.r.r suffix4679 = some suffix4712 := by decide +kernel

private theorem ok_root_2_3_2_b31_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.r.l.v).add T3_2.r.l.v).add T4_3.r.r.v).add T5_2.r.l.v) T1_6.r.l T2_11.r.l T3_2.r.l T4_3.r.r T5_2.r.l suffix4712 = some suffix4745 := by decide +kernel

private theorem ok_root_2_3_2_b31_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.r.l.v).add T3_2.r.l.v).add T4_3.r.r.v).add T5_2.r.r.v) T1_6.r.l T2_11.r.l T3_2.r.l T4_3.r.r T5_2.r.r suffix4745 = some suffix4778 := by decide +kernel

private theorem ok_root_2_3_2_b31_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.r.l.v).add T3_2.r.r.v).add T4_3.r.l.v).add T5_2.r.l.v) T1_6.r.l T2_11.r.l T3_2.r.r T4_3.r.l T5_2.r.l suffix4778 = some suffix4779 := by decide +kernel

private theorem ok_root_2_3_2_b31_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.r.l.v).add T3_2.r.r.v).add T4_3.r.l.v).add T5_2.r.r.v) T1_6.r.l T2_11.r.l T3_2.r.r T4_3.r.l T5_2.r.r suffix4779 = some suffix4812 := by decide +kernel

private theorem ok_root_2_3_2_b31_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.r.l.v).add T3_2.r.r.v).add T4_3.r.r.v).add T5_2.r.l.v) T1_6.r.l T2_11.r.l T3_2.r.r T4_3.r.r T5_2.r.l suffix4812 = some suffix4813 := by decide +kernel

private theorem ok_root_2_3_2_b31_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.r.l.v).add T3_2.r.r.v).add T4_3.r.r.v).add T5_2.r.r.v) T1_6.r.l T2_11.r.l T3_2.r.r T4_3.r.r T5_2.r.r suffix4813 = some suffix4846 := by decide +kernel

private theorem ok_root_2_3_2_b31_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.r.r.v).add T3_2.r.l.v).add T4_3.r.l.v).add T5_2.r.l.v) T1_6.r.l T2_11.r.r T3_2.r.l T4_3.r.l T5_2.r.l suffix4846 = some suffix4879 := by decide +kernel

private theorem ok_root_2_3_2_b31_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.r.r.v).add T3_2.r.l.v).add T4_3.r.l.v).add T5_2.r.r.v) T1_6.r.l T2_11.r.r T3_2.r.l T4_3.r.l T5_2.r.r suffix4879 = some suffix4912 := by decide +kernel

private theorem ok_root_2_3_2_b31_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.r.r.v).add T3_2.r.l.v).add T4_3.r.r.v).add T5_2.r.l.v) T1_6.r.l T2_11.r.r T3_2.r.l T4_3.r.r T5_2.r.l suffix4912 = some suffix4913 := by decide +kernel

private theorem ok_root_2_3_2_b31_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.r.r.v).add T3_2.r.l.v).add T4_3.r.r.v).add T5_2.r.r.v) T1_6.r.l T2_11.r.r T3_2.r.l T4_3.r.r T5_2.r.r suffix4913 = some suffix4946 := by decide +kernel

private theorem ok_root_2_3_2_b31_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.r.r.v).add T3_2.r.r.v).add T4_3.r.l.v).add T5_2.r.l.v) T1_6.r.l T2_11.r.r T3_2.r.r T4_3.r.l T5_2.r.l suffix4946 = some suffix4947 := by decide +kernel

private theorem ok_root_2_3_2_b31_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.r.r.v).add T3_2.r.r.v).add T4_3.r.l.v).add T5_2.r.r.v) T1_6.r.l T2_11.r.r T3_2.r.r T4_3.r.l T5_2.r.r suffix4947 = some suffix4980 := by decide +kernel

private theorem ok_root_2_3_2_b31_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.r.r.v).add T3_2.r.r.v).add T4_3.r.r.v).add T5_2.r.l.v) T1_6.r.l T2_11.r.r T3_2.r.r T4_3.r.r T5_2.r.l suffix4980 = some suffix4981 := by decide +kernel

private theorem ok_root_2_3_2_b31_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.r.r.v).add T3_2.r.r.v).add T4_3.r.r.v).add T5_2.r.r.v) T1_6.r.l T2_11.r.r T3_2.r.r T4_3.r.r T5_2.r.r suffix4981 = some suffix5014 := by decide +kernel

private theorem ok_root_2_3_2_b31_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.r.l.v).add T3_2.r.l.v).add T4_3.r.l.v).add T5_2.r.l.v) T1_6.r.r T2_11.r.l T3_2.r.l T4_3.r.l T5_2.r.l suffix5014 = some suffix5047 := by decide +kernel

private theorem ok_root_2_3_2_b31_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.r.l.v).add T3_2.r.l.v).add T4_3.r.l.v).add T5_2.r.r.v) T1_6.r.r T2_11.r.l T3_2.r.l T4_3.r.l T5_2.r.r suffix5047 = some suffix5080 := by decide +kernel

private theorem ok_root_2_3_2_b31_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.r.l.v).add T3_2.r.l.v).add T4_3.r.r.v).add T5_2.r.l.v) T1_6.r.r T2_11.r.l T3_2.r.l T4_3.r.r T5_2.r.l suffix5080 = some suffix5113 := by decide +kernel

private theorem ok_root_2_3_2_b31_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.r.l.v).add T3_2.r.l.v).add T4_3.r.r.v).add T5_2.r.r.v) T1_6.r.r T2_11.r.l T3_2.r.l T4_3.r.r T5_2.r.r suffix5113 = some suffix5146 := by decide +kernel

private theorem ok_root_2_3_2_b31_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.r.l.v).add T3_2.r.r.v).add T4_3.r.l.v).add T5_2.r.l.v) T1_6.r.r T2_11.r.l T3_2.r.r T4_3.r.l T5_2.r.l suffix5146 = some suffix5179 := by decide +kernel

private theorem ok_root_2_3_2_b31_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.r.l.v).add T3_2.r.r.v).add T4_3.r.l.v).add T5_2.r.r.v) T1_6.r.r T2_11.r.l T3_2.r.r T4_3.r.l T5_2.r.r suffix5179 = some suffix5212 := by decide +kernel

private theorem ok_root_2_3_2_b31_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.r.l.v).add T3_2.r.r.v).add T4_3.r.r.v).add T5_2.r.l.v) T1_6.r.r T2_11.r.l T3_2.r.r T4_3.r.r T5_2.r.l suffix5212 = some suffix5245 := by decide +kernel

private theorem ok_root_2_3_2_b31_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.r.l.v).add T3_2.r.r.v).add T4_3.r.r.v).add T5_2.r.r.v) T1_6.r.r T2_11.r.l T3_2.r.r T4_3.r.r T5_2.r.r suffix5245 = some suffix5278 := by decide +kernel

private theorem ok_root_2_3_2_b31_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.r.r.v).add T3_2.r.l.v).add T4_3.r.l.v).add T5_2.r.l.v) T1_6.r.r T2_11.r.r T3_2.r.l T4_3.r.l T5_2.r.l suffix5278 = some suffix5311 := by decide +kernel

private theorem ok_root_2_3_2_b31_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.r.r.v).add T3_2.r.l.v).add T4_3.r.l.v).add T5_2.r.r.v) T1_6.r.r T2_11.r.r T3_2.r.l T4_3.r.l T5_2.r.r suffix5311 = some suffix5344 := by decide +kernel

private theorem ok_root_2_3_2_b31_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.r.r.v).add T3_2.r.l.v).add T4_3.r.r.v).add T5_2.r.l.v) T1_6.r.r T2_11.r.r T3_2.r.l T4_3.r.r T5_2.r.l suffix5344 = some suffix5377 := by decide +kernel

private theorem ok_root_2_3_2_b31_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.r.r.v).add T3_2.r.l.v).add T4_3.r.r.v).add T5_2.r.r.v) T1_6.r.r T2_11.r.r T3_2.r.l T4_3.r.r T5_2.r.r suffix5377 = some suffix5410 := by decide +kernel

private theorem ok_root_2_3_2_b31_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.r.r.v).add T3_2.r.r.v).add T4_3.r.l.v).add T5_2.r.l.v) T1_6.r.r T2_11.r.r T3_2.r.r T4_3.r.l T5_2.r.l suffix5410 = some suffix5443 := by decide +kernel

private theorem ok_root_2_3_2_b31_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.r.r.v).add T3_2.r.r.v).add T4_3.r.l.v).add T5_2.r.r.v) T1_6.r.r T2_11.r.r T3_2.r.r T4_3.r.l T5_2.r.r suffix5443 = some suffix5476 := by decide +kernel

private theorem ok_root_2_3_2_b31_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.r.r.v).add T3_2.r.r.v).add T4_3.r.r.v).add T5_2.r.l.v) T1_6.r.r T2_11.r.r T3_2.r.r T4_3.r.r T5_2.r.l suffix5476 = some suffix5509 := by decide +kernel

private theorem ok_root_2_3_2_b31_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.r.r.v).add T3_2.r.r.v).add T4_3.r.r.v).add T5_2.r.r.v) T1_6.r.r T2_11.r.r T3_2.r.r T4_3.r.r T5_2.r.r suffix5509 = some suffix5542 := by decide +kernel

private theorem ok_root_2_3_2_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_11.r.v).add T3_2.r.v).add T4_3.r.v).add T5_2.r.v) T1_6.r T2_11.r T3_2.r T4_3.r T5_2.r suffix4645 = some suffix5542 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_6.r T2_11.r T3_2.r T4_3.r T5_2.r suffix4646 = some suffix5542
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5014)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4846)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4778)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4712)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4679)
            · exact ok_root_2_3_2_b31_b0
            · exact ok_root_2_3_2_b31_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4745)
            · exact ok_root_2_3_2_b31_b2
            · exact ok_root_2_3_2_b31_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4812)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4779)
            · exact ok_root_2_3_2_b31_b4
            · exact ok_root_2_3_2_b31_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4813)
            · exact ok_root_2_3_2_b31_b6
            · exact ok_root_2_3_2_b31_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4946)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4912)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4879)
            · exact ok_root_2_3_2_b31_b8
            · exact ok_root_2_3_2_b31_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4913)
            · exact ok_root_2_3_2_b31_b10
            · exact ok_root_2_3_2_b31_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4980)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4947)
            · exact ok_root_2_3_2_b31_b12
            · exact ok_root_2_3_2_b31_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4981)
            · exact ok_root_2_3_2_b31_b14
            · exact ok_root_2_3_2_b31_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5278)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5146)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5080)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5047)
            · exact ok_root_2_3_2_b31_b16
            · exact ok_root_2_3_2_b31_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5113)
            · exact ok_root_2_3_2_b31_b18
            · exact ok_root_2_3_2_b31_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5212)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5179)
            · exact ok_root_2_3_2_b31_b20
            · exact ok_root_2_3_2_b31_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5245)
            · exact ok_root_2_3_2_b31_b22
            · exact ok_root_2_3_2_b31_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5410)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5344)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5311)
            · exact ok_root_2_3_2_b31_b24
            · exact ok_root_2_3_2_b31_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5377)
            · exact ok_root_2_3_2_b31_b26
            · exact ok_root_2_3_2_b31_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5476)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5443)
            · exact ok_root_2_3_2_b31_b28
            · exact ok_root_2_3_2_b31_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5509)
            · exact ok_root_2_3_2_b31_b30
            · exact ok_root_2_3_2_b31_b31

private theorem ok_root_2_3_2 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_6.v).add T2_11.v).add T3_2.v).add T4_3.v).add T5_2.v) T1_6 T2_11 T3_2 T4_3 T5_2 suffix352 = some suffix5542 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_6 T2_11 T3_2 T4_3 T5_2 suffix353 = some suffix5542
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1183)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1033)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix919)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix620)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix380)
            · exact ok_root_2_3_2_b0
            · exact ok_root_2_3_2_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix631)
            · exact ok_root_2_3_2_b2
            · exact ok_root_2_3_2_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix935)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix920)
            · exact ok_root_2_3_2_b4
            · exact ok_root_2_3_2_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix936)
            · exact ok_root_2_3_2_b6
            · exact ok_root_2_3_2_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1076)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1059)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1044)
            · exact ok_root_2_3_2_b8
            · exact ok_root_2_3_2_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1060)
            · exact ok_root_2_3_2_b10
            · exact ok_root_2_3_2_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1092)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1077)
            · exact ok_root_2_3_2_b12
            · exact ok_root_2_3_2_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1093)
            · exact ok_root_2_3_2_b14
            · exact ok_root_2_3_2_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2914)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2396)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1824)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1280)
            · exact ok_root_2_3_2_b16
            · exact ok_root_2_3_2_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1839)
            · exact ok_root_2_3_2_b18
            · exact ok_root_2_3_2_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2520)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2411)
            · exact ok_root_2_3_2_b20
            · exact ok_root_2_3_2_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2535)
            · exact ok_root_2_3_2_b22
            · exact ok_root_2_3_2_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4172)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3650)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3136)
            · exact ok_root_2_3_2_b24
            · exact ok_root_2_3_2_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3666)
            · exact ok_root_2_3_2_b26
            · exact ok_root_2_3_2_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4619)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4269)
            · exact ok_root_2_3_2_b28
            · exact ok_root_2_3_2_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4645)
            · exact ok_root_2_3_2_b30
            · exact ok_root_2_3_2_b31

private theorem ok_root_2_3_3_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_11.l.v).add T3_2.l.v).add T4_3.l.v).add T5_3.l.v) T1_6.l T2_11.l T3_2.l T4_3.l T5_3.l suffix5543 = some suffix5550 := by decide +kernel

private theorem ok_root_2_3_3_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_11.l.v).add T3_2.l.v).add T4_3.l.v).add T5_3.r.v) T1_6.l T2_11.l T3_2.l T4_3.l T5_3.r suffix5550 = some suffix5550 := by decide +kernel

private theorem ok_root_2_3_3_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_11.l.v).add T3_2.l.v).add T4_3.r.v).add T5_3.l.v) T1_6.l T2_11.l T3_2.l T4_3.r T5_3.l suffix5550 = some suffix5657 := by decide +kernel

private theorem ok_root_2_3_3_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_11.l.v).add T3_2.l.v).add T4_3.r.v).add T5_3.r.v) T1_6.l T2_11.l T3_2.l T4_3.r T5_3.r suffix5657 = some suffix5658 := by decide +kernel

private theorem ok_root_2_3_3_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_11.l.v).add T3_2.r.v).add T4_3.l.v).add T5_3.l.v) T1_6.l T2_11.l T3_2.r T4_3.l T5_3.l suffix5658 = some suffix5661 := by decide +kernel

private theorem ok_root_2_3_3_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_11.l.v).add T3_2.r.v).add T4_3.l.v).add T5_3.r.v) T1_6.l T2_11.l T3_2.r T4_3.l T5_3.r suffix5661 = some suffix5661 := by decide +kernel

private theorem ok_root_2_3_3_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_11.l.v).add T3_2.r.v).add T4_3.r.v).add T5_3.l.v) T1_6.l T2_11.l T3_2.r T4_3.r T5_3.l suffix5661 = some suffix5802 := by decide +kernel

private theorem ok_root_2_3_3_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_11.l.v).add T3_2.r.v).add T4_3.r.v).add T5_3.r.v) T1_6.l T2_11.l T3_2.r T4_3.r T5_3.r suffix5802 = some suffix5804 := by decide +kernel

private theorem ok_root_2_3_3_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_11.r.v).add T3_2.l.v).add T4_3.l.v).add T5_3.l.v) T1_6.l T2_11.r T3_2.l T4_3.l T5_3.l suffix5804 = some suffix5808 := by decide +kernel

private theorem ok_root_2_3_3_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_11.r.v).add T3_2.l.v).add T4_3.l.v).add T5_3.r.v) T1_6.l T2_11.r T3_2.l T4_3.l T5_3.r suffix5808 = some suffix5808 := by decide +kernel

private theorem ok_root_2_3_3_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_11.r.v).add T3_2.l.v).add T4_3.r.v).add T5_3.l.v) T1_6.l T2_11.r T3_2.l T4_3.r T5_3.l suffix5808 = some suffix5832 := by decide +kernel

private theorem ok_root_2_3_3_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_11.r.v).add T3_2.l.v).add T4_3.r.v).add T5_3.r.v) T1_6.l T2_11.r T3_2.l T4_3.r T5_3.r suffix5832 = some suffix5832 := by decide +kernel

private theorem ok_root_2_3_3_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_11.r.v).add T3_2.r.v).add T4_3.l.v).add T5_3.l.v) T1_6.l T2_11.r T3_2.r T4_3.l T5_3.l suffix5832 = some suffix5836 := by decide +kernel

private theorem ok_root_2_3_3_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_11.r.v).add T3_2.r.v).add T4_3.l.v).add T5_3.r.v) T1_6.l T2_11.r T3_2.r T4_3.l T5_3.r suffix5836 = some suffix5836 := by decide +kernel

private theorem ok_root_2_3_3_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_11.r.v).add T3_2.r.v).add T4_3.r.v).add T5_3.l.v) T1_6.l T2_11.r T3_2.r T4_3.r T5_3.l suffix5836 = some suffix5919 := by decide +kernel

private theorem ok_root_2_3_3_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_11.r.v).add T3_2.r.v).add T4_3.r.v).add T5_3.r.v) T1_6.l T2_11.r T3_2.r T4_3.r T5_3.r suffix5919 = some suffix5922 := by decide +kernel

private theorem ok_root_2_3_3_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_11.l.v).add T3_2.l.v).add T4_3.l.v).add T5_3.l.v) T1_6.r T2_11.l T3_2.l T4_3.l T5_3.l suffix5922 = some suffix6012 := by decide +kernel

private theorem ok_root_2_3_3_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_11.l.v).add T3_2.l.v).add T4_3.l.v).add T5_3.r.v) T1_6.r T2_11.l T3_2.l T4_3.l T5_3.r suffix6012 = some suffix6013 := by decide +kernel

private theorem ok_root_2_3_3_b18_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.l.l.v).add T3_2.l.l.v).add T4_3.r.l.v).add T5_3.l.l.v) T1_6.r.l T2_11.l.l T3_2.l.l T4_3.r.l T5_3.l.l suffix6014 = some suffix6029 := by decide +kernel

private theorem ok_root_2_3_3_b18_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.l.l.v).add T3_2.l.l.v).add T4_3.r.l.v).add T5_3.l.r.v) T1_6.r.l T2_11.l.l T3_2.l.l T4_3.r.l T5_3.l.r suffix6029 = some suffix6030 := by decide +kernel

private theorem ok_root_2_3_3_b18_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.l.l.v).add T3_2.l.l.v).add T4_3.r.r.v).add T5_3.l.l.v) T1_6.r.l T2_11.l.l T3_2.l.l T4_3.r.r T5_3.l.l suffix6030 = some suffix6031 := by decide +kernel

private theorem ok_root_2_3_3_b18_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.l.l.v).add T3_2.l.l.v).add T4_3.r.r.v).add T5_3.l.r.v) T1_6.r.l T2_11.l.l T3_2.l.l T4_3.r.r T5_3.l.r suffix6031 = some suffix6032 := by decide +kernel

private theorem ok_root_2_3_3_b18_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.l.l.v).add T3_2.l.r.v).add T4_3.r.l.v).add T5_3.l.l.v) T1_6.r.l T2_11.l.l T3_2.l.r T4_3.r.l T5_3.l.l suffix6032 = some suffix6056 := by decide +kernel

private theorem ok_root_2_3_3_b18_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.l.l.v).add T3_2.l.r.v).add T4_3.r.l.v).add T5_3.l.r.v) T1_6.r.l T2_11.l.l T3_2.l.r T4_3.r.l T5_3.l.r suffix6056 = some suffix6057 := by decide +kernel

private theorem ok_root_2_3_3_b18_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.l.l.v).add T3_2.l.r.v).add T4_3.r.r.v).add T5_3.l.l.v) T1_6.r.l T2_11.l.l T3_2.l.r T4_3.r.r T5_3.l.l suffix6057 = some suffix6081 := by decide +kernel

private theorem ok_root_2_3_3_b18_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.l.l.v).add T3_2.l.r.v).add T4_3.r.r.v).add T5_3.l.r.v) T1_6.r.l T2_11.l.l T3_2.l.r T4_3.r.r T5_3.l.r suffix6081 = some suffix6082 := by decide +kernel

private theorem ok_root_2_3_3_b18_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.l.r.v).add T3_2.l.l.v).add T4_3.r.l.v).add T5_3.l.l.v) T1_6.r.l T2_11.l.r T3_2.l.l T4_3.r.l T5_3.l.l suffix6082 = some suffix6107 := by decide +kernel

private theorem ok_root_2_3_3_b18_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.l.r.v).add T3_2.l.l.v).add T4_3.r.l.v).add T5_3.l.r.v) T1_6.r.l T2_11.l.r T3_2.l.l T4_3.r.l T5_3.l.r suffix6107 = some suffix6108 := by decide +kernel

private theorem ok_root_2_3_3_b18_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.l.r.v).add T3_2.l.l.v).add T4_3.r.r.v).add T5_3.l.l.v) T1_6.r.l T2_11.l.r T3_2.l.l T4_3.r.r T5_3.l.l suffix6108 = some suffix6122 := by decide +kernel

private theorem ok_root_2_3_3_b18_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.l.r.v).add T3_2.l.l.v).add T4_3.r.r.v).add T5_3.l.r.v) T1_6.r.l T2_11.l.r T3_2.l.l T4_3.r.r T5_3.l.r suffix6122 = some suffix6123 := by decide +kernel

private theorem ok_root_2_3_3_b18_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.l.r.v).add T3_2.l.r.v).add T4_3.r.l.v).add T5_3.l.l.v) T1_6.r.l T2_11.l.r T3_2.l.r T4_3.r.l T5_3.l.l suffix6123 = some suffix6156 := by decide +kernel

private theorem ok_root_2_3_3_b18_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.l.r.v).add T3_2.l.r.v).add T4_3.r.l.v).add T5_3.l.r.v) T1_6.r.l T2_11.l.r T3_2.l.r T4_3.r.l T5_3.l.r suffix6156 = some suffix6168 := by decide +kernel

private theorem ok_root_2_3_3_b18_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.l.r.v).add T3_2.l.r.v).add T4_3.r.r.v).add T5_3.l.l.v) T1_6.r.l T2_11.l.r T3_2.l.r T4_3.r.r T5_3.l.l suffix6168 = some suffix6201 := by decide +kernel

private theorem ok_root_2_3_3_b18_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.l.r.v).add T3_2.l.r.v).add T4_3.r.r.v).add T5_3.l.r.v) T1_6.r.l T2_11.l.r T3_2.l.r T4_3.r.r T5_3.l.r suffix6201 = some suffix6219 := by decide +kernel

private theorem ok_root_2_3_3_b18_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.l.l.v).add T3_2.l.l.v).add T4_3.r.l.v).add T5_3.l.l.v) T1_6.r.r T2_11.l.l T3_2.l.l T4_3.r.l T5_3.l.l suffix6219 = some suffix6220 := by decide +kernel

private theorem ok_root_2_3_3_b18_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.l.l.v).add T3_2.l.l.v).add T4_3.r.l.v).add T5_3.l.r.v) T1_6.r.r T2_11.l.l T3_2.l.l T4_3.r.l T5_3.l.r suffix6220 = some suffix6221 := by decide +kernel

private theorem ok_root_2_3_3_b18_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.l.l.v).add T3_2.l.l.v).add T4_3.r.r.v).add T5_3.l.l.v) T1_6.r.r T2_11.l.l T3_2.l.l T4_3.r.r T5_3.l.l suffix6221 = some suffix6222 := by decide +kernel

private theorem ok_root_2_3_3_b18_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.l.l.v).add T3_2.l.l.v).add T4_3.r.r.v).add T5_3.l.r.v) T1_6.r.r T2_11.l.l T3_2.l.l T4_3.r.r T5_3.l.r suffix6222 = some suffix6222 := by decide +kernel

private theorem ok_root_2_3_3_b18_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.l.l.v).add T3_2.l.r.v).add T4_3.r.l.v).add T5_3.l.l.v) T1_6.r.r T2_11.l.l T3_2.l.r T4_3.r.l T5_3.l.l suffix6222 = some suffix6223 := by decide +kernel

private theorem ok_root_2_3_3_b18_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.l.l.v).add T3_2.l.r.v).add T4_3.r.l.v).add T5_3.l.r.v) T1_6.r.r T2_11.l.l T3_2.l.r T4_3.r.l T5_3.l.r suffix6223 = some suffix6224 := by decide +kernel

private theorem ok_root_2_3_3_b18_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.l.l.v).add T3_2.l.r.v).add T4_3.r.r.v).add T5_3.l.l.v) T1_6.r.r T2_11.l.l T3_2.l.r T4_3.r.r T5_3.l.l suffix6224 = some suffix6225 := by decide +kernel

private theorem ok_root_2_3_3_b18_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.l.l.v).add T3_2.l.r.v).add T4_3.r.r.v).add T5_3.l.r.v) T1_6.r.r T2_11.l.l T3_2.l.r T4_3.r.r T5_3.l.r suffix6225 = some suffix6226 := by decide +kernel

private theorem ok_root_2_3_3_b18_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.l.r.v).add T3_2.l.l.v).add T4_3.r.l.v).add T5_3.l.l.v) T1_6.r.r T2_11.l.r T3_2.l.l T4_3.r.l T5_3.l.l suffix6226 = some suffix6245 := by decide +kernel

private theorem ok_root_2_3_3_b18_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.l.r.v).add T3_2.l.l.v).add T4_3.r.l.v).add T5_3.l.r.v) T1_6.r.r T2_11.l.r T3_2.l.l T4_3.r.l T5_3.l.r suffix6245 = some suffix6246 := by decide +kernel

private theorem ok_root_2_3_3_b18_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.l.r.v).add T3_2.l.l.v).add T4_3.r.r.v).add T5_3.l.l.v) T1_6.r.r T2_11.l.r T3_2.l.l T4_3.r.r T5_3.l.l suffix6246 = some suffix6247 := by decide +kernel

private theorem ok_root_2_3_3_b18_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.l.r.v).add T3_2.l.l.v).add T4_3.r.r.v).add T5_3.l.r.v) T1_6.r.r T2_11.l.r T3_2.l.l T4_3.r.r T5_3.l.r suffix6247 = some suffix6248 := by decide +kernel

private theorem ok_root_2_3_3_b18_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.l.r.v).add T3_2.l.r.v).add T4_3.r.l.v).add T5_3.l.l.v) T1_6.r.r T2_11.l.r T3_2.l.r T4_3.r.l T5_3.l.l suffix6248 = some suffix6281 := by decide +kernel

private theorem ok_root_2_3_3_b18_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.l.r.v).add T3_2.l.r.v).add T4_3.r.l.v).add T5_3.l.r.v) T1_6.r.r T2_11.l.r T3_2.l.r T4_3.r.l T5_3.l.r suffix6281 = some suffix6290 := by decide +kernel

private theorem ok_root_2_3_3_b18_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.l.r.v).add T3_2.l.r.v).add T4_3.r.r.v).add T5_3.l.l.v) T1_6.r.r T2_11.l.r T3_2.l.r T4_3.r.r T5_3.l.l suffix6290 = some suffix6323 := by decide +kernel

private theorem ok_root_2_3_3_b18_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.l.r.v).add T3_2.l.r.v).add T4_3.r.r.v).add T5_3.l.r.v) T1_6.r.r T2_11.l.r T3_2.l.r T4_3.r.r T5_3.l.r suffix6323 = some suffix6339 := by decide +kernel

private theorem ok_root_2_3_3_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_11.l.v).add T3_2.l.v).add T4_3.r.v).add T5_3.l.v) T1_6.r T2_11.l T3_2.l T4_3.r T5_3.l suffix6013 = some suffix6339 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_6.r T2_11.l T3_2.l T4_3.r T5_3.l suffix6014 = some suffix6339
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6219)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6082)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6032)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6030)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6029)
            · exact ok_root_2_3_3_b18_b0
            · exact ok_root_2_3_3_b18_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6031)
            · exact ok_root_2_3_3_b18_b2
            · exact ok_root_2_3_3_b18_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6057)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6056)
            · exact ok_root_2_3_3_b18_b4
            · exact ok_root_2_3_3_b18_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6081)
            · exact ok_root_2_3_3_b18_b6
            · exact ok_root_2_3_3_b18_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6123)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6108)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6107)
            · exact ok_root_2_3_3_b18_b8
            · exact ok_root_2_3_3_b18_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6122)
            · exact ok_root_2_3_3_b18_b10
            · exact ok_root_2_3_3_b18_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6168)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6156)
            · exact ok_root_2_3_3_b18_b12
            · exact ok_root_2_3_3_b18_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6201)
            · exact ok_root_2_3_3_b18_b14
            · exact ok_root_2_3_3_b18_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6226)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6222)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6221)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6220)
            · exact ok_root_2_3_3_b18_b16
            · exact ok_root_2_3_3_b18_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6222)
            · exact ok_root_2_3_3_b18_b18
            · exact ok_root_2_3_3_b18_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6224)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6223)
            · exact ok_root_2_3_3_b18_b20
            · exact ok_root_2_3_3_b18_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6225)
            · exact ok_root_2_3_3_b18_b22
            · exact ok_root_2_3_3_b18_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6248)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6246)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6245)
            · exact ok_root_2_3_3_b18_b24
            · exact ok_root_2_3_3_b18_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6247)
            · exact ok_root_2_3_3_b18_b26
            · exact ok_root_2_3_3_b18_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6290)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6281)
            · exact ok_root_2_3_3_b18_b28
            · exact ok_root_2_3_3_b18_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6323)
            · exact ok_root_2_3_3_b18_b30
            · exact ok_root_2_3_3_b18_b31

private theorem ok_root_2_3_3_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_11.l.v).add T3_2.l.v).add T4_3.r.v).add T5_3.r.v) T1_6.r T2_11.l T3_2.l T4_3.r T5_3.r suffix6339 = some suffix6342 := by decide +kernel

private theorem ok_root_2_3_3_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_11.l.v).add T3_2.r.v).add T4_3.l.v).add T5_3.l.v) T1_6.r T2_11.l T3_2.r T4_3.l T5_3.l suffix6342 = some suffix6351 := by decide +kernel

private theorem ok_root_2_3_3_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_11.l.v).add T3_2.r.v).add T4_3.l.v).add T5_3.r.v) T1_6.r T2_11.l T3_2.r T4_3.l T5_3.r suffix6351 = some suffix6351 := by decide +kernel

private theorem ok_root_2_3_3_b22_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.l.l.v).add T3_2.r.l.v).add T4_3.r.l.v).add T5_3.l.l.v) T1_6.r.l T2_11.l.l T3_2.r.l T4_3.r.l T5_3.l.l suffix6352 = some suffix6364 := by decide +kernel

private theorem ok_root_2_3_3_b22_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.l.l.v).add T3_2.r.l.v).add T4_3.r.l.v).add T5_3.l.r.v) T1_6.r.l T2_11.l.l T3_2.r.l T4_3.r.l T5_3.l.r suffix6364 = some suffix6365 := by decide +kernel

private theorem ok_root_2_3_3_b22_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.l.l.v).add T3_2.r.l.v).add T4_3.r.r.v).add T5_3.l.l.v) T1_6.r.l T2_11.l.l T3_2.r.l T4_3.r.r T5_3.l.l suffix6365 = some suffix6386 := by decide +kernel

private theorem ok_root_2_3_3_b22_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.l.l.v).add T3_2.r.l.v).add T4_3.r.r.v).add T5_3.l.r.v) T1_6.r.l T2_11.l.l T3_2.r.l T4_3.r.r T5_3.l.r suffix6386 = some suffix6387 := by decide +kernel

private theorem ok_root_2_3_3_b22_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.l.l.v).add T3_2.r.r.v).add T4_3.r.l.v).add T5_3.l.l.v) T1_6.r.l T2_11.l.l T3_2.r.r T4_3.r.l T5_3.l.l suffix6387 = some suffix6388 := by decide +kernel

private theorem ok_root_2_3_3_b22_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.l.l.v).add T3_2.r.r.v).add T4_3.r.l.v).add T5_3.l.r.v) T1_6.r.l T2_11.l.l T3_2.r.r T4_3.r.l T5_3.l.r suffix6388 = some suffix6388 := by decide +kernel

private theorem ok_root_2_3_3_b22_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.l.l.v).add T3_2.r.r.v).add T4_3.r.r.v).add T5_3.l.l.v) T1_6.r.l T2_11.l.l T3_2.r.r T4_3.r.r T5_3.l.l suffix6388 = some suffix6389 := by decide +kernel

private theorem ok_root_2_3_3_b22_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.l.l.v).add T3_2.r.r.v).add T4_3.r.r.v).add T5_3.l.r.v) T1_6.r.l T2_11.l.l T3_2.r.r T4_3.r.r T5_3.l.r suffix6389 = some suffix6390 := by decide +kernel

private theorem ok_root_2_3_3_b22_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.l.r.v).add T3_2.r.l.v).add T4_3.r.l.v).add T5_3.l.l.v) T1_6.r.l T2_11.l.r T3_2.r.l T4_3.r.l T5_3.l.l suffix6390 = some suffix6423 := by decide +kernel

private theorem ok_root_2_3_3_b22_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.l.r.v).add T3_2.r.l.v).add T4_3.r.l.v).add T5_3.l.r.v) T1_6.r.l T2_11.l.r T3_2.r.l T4_3.r.l T5_3.l.r suffix6423 = some suffix6433 := by decide +kernel

private theorem ok_root_2_3_3_b22_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.l.r.v).add T3_2.r.l.v).add T4_3.r.r.v).add T5_3.l.l.v) T1_6.r.l T2_11.l.r T3_2.r.l T4_3.r.r T5_3.l.l suffix6433 = some suffix6466 := by decide +kernel

private theorem ok_root_2_3_3_b22_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.l.r.v).add T3_2.r.l.v).add T4_3.r.r.v).add T5_3.l.r.v) T1_6.r.l T2_11.l.r T3_2.r.l T4_3.r.r T5_3.l.r suffix6466 = some suffix6493 := by decide +kernel

private theorem ok_root_2_3_3_b22_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.l.r.v).add T3_2.r.r.v).add T4_3.r.l.v).add T5_3.l.l.v) T1_6.r.l T2_11.l.r T3_2.r.r T4_3.r.l T5_3.l.l suffix6493 = some suffix6494 := by decide +kernel

private theorem ok_root_2_3_3_b22_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.l.r.v).add T3_2.r.r.v).add T4_3.r.l.v).add T5_3.l.r.v) T1_6.r.l T2_11.l.r T3_2.r.r T4_3.r.l T5_3.l.r suffix6494 = some suffix6495 := by decide +kernel

private theorem ok_root_2_3_3_b22_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.l.r.v).add T3_2.r.r.v).add T4_3.r.r.v).add T5_3.l.l.v) T1_6.r.l T2_11.l.r T3_2.r.r T4_3.r.r T5_3.l.l suffix6495 = some suffix6528 := by decide +kernel

private theorem ok_root_2_3_3_b22_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.l.r.v).add T3_2.r.r.v).add T4_3.r.r.v).add T5_3.l.r.v) T1_6.r.l T2_11.l.r T3_2.r.r T4_3.r.r T5_3.l.r suffix6528 = some suffix6548 := by decide +kernel

private theorem ok_root_2_3_3_b22_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.l.l.v).add T3_2.r.l.v).add T4_3.r.l.v).add T5_3.l.l.v) T1_6.r.r T2_11.l.l T3_2.r.l T4_3.r.l T5_3.l.l suffix6548 = some suffix6549 := by decide +kernel

private theorem ok_root_2_3_3_b22_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.l.l.v).add T3_2.r.l.v).add T4_3.r.l.v).add T5_3.l.r.v) T1_6.r.r T2_11.l.l T3_2.r.l T4_3.r.l T5_3.l.r suffix6549 = some suffix6550 := by decide +kernel

private theorem ok_root_2_3_3_b22_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.l.l.v).add T3_2.r.l.v).add T4_3.r.r.v).add T5_3.l.l.v) T1_6.r.r T2_11.l.l T3_2.r.l T4_3.r.r T5_3.l.l suffix6550 = some suffix6551 := by decide +kernel

private theorem ok_root_2_3_3_b22_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.l.l.v).add T3_2.r.l.v).add T4_3.r.r.v).add T5_3.l.r.v) T1_6.r.r T2_11.l.l T3_2.r.l T4_3.r.r T5_3.l.r suffix6551 = some suffix6552 := by decide +kernel

private theorem ok_root_2_3_3_b22_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.l.l.v).add T3_2.r.r.v).add T4_3.r.l.v).add T5_3.l.l.v) T1_6.r.r T2_11.l.l T3_2.r.r T4_3.r.l T5_3.l.l suffix6552 = some suffix6553 := by decide +kernel

private theorem ok_root_2_3_3_b22_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.l.l.v).add T3_2.r.r.v).add T4_3.r.l.v).add T5_3.l.r.v) T1_6.r.r T2_11.l.l T3_2.r.r T4_3.r.l T5_3.l.r suffix6553 = some suffix6553 := by decide +kernel

private theorem ok_root_2_3_3_b22_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.l.l.v).add T3_2.r.r.v).add T4_3.r.r.v).add T5_3.l.l.v) T1_6.r.r T2_11.l.l T3_2.r.r T4_3.r.r T5_3.l.l suffix6553 = some suffix6554 := by decide +kernel

private theorem ok_root_2_3_3_b22_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.l.l.v).add T3_2.r.r.v).add T4_3.r.r.v).add T5_3.l.r.v) T1_6.r.r T2_11.l.l T3_2.r.r T4_3.r.r T5_3.l.r suffix6554 = some suffix6554 := by decide +kernel

private theorem ok_root_2_3_3_b22_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.l.r.v).add T3_2.r.l.v).add T4_3.r.l.v).add T5_3.l.l.v) T1_6.r.r T2_11.l.r T3_2.r.l T4_3.r.l T5_3.l.l suffix6554 = some suffix6586 := by decide +kernel

private theorem ok_root_2_3_3_b22_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.l.r.v).add T3_2.r.l.v).add T4_3.r.l.v).add T5_3.l.r.v) T1_6.r.r T2_11.l.r T3_2.r.l T4_3.r.l T5_3.l.r suffix6586 = some suffix6594 := by decide +kernel

private theorem ok_root_2_3_3_b22_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.l.r.v).add T3_2.r.l.v).add T4_3.r.r.v).add T5_3.l.l.v) T1_6.r.r T2_11.l.r T3_2.r.l T4_3.r.r T5_3.l.l suffix6594 = some suffix6627 := by decide +kernel

private theorem ok_root_2_3_3_b22_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.l.r.v).add T3_2.r.l.v).add T4_3.r.r.v).add T5_3.l.r.v) T1_6.r.r T2_11.l.r T3_2.r.l T4_3.r.r T5_3.l.r suffix6627 = some suffix6652 := by decide +kernel

private theorem ok_root_2_3_3_b22_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.l.r.v).add T3_2.r.r.v).add T4_3.r.l.v).add T5_3.l.l.v) T1_6.r.r T2_11.l.r T3_2.r.r T4_3.r.l T5_3.l.l suffix6652 = some suffix6653 := by decide +kernel

private theorem ok_root_2_3_3_b22_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.l.r.v).add T3_2.r.r.v).add T4_3.r.l.v).add T5_3.l.r.v) T1_6.r.r T2_11.l.r T3_2.r.r T4_3.r.l T5_3.l.r suffix6653 = some suffix6654 := by decide +kernel

private theorem ok_root_2_3_3_b22_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.l.r.v).add T3_2.r.r.v).add T4_3.r.r.v).add T5_3.l.l.v) T1_6.r.r T2_11.l.r T3_2.r.r T4_3.r.r T5_3.l.l suffix6654 = some suffix6686 := by decide +kernel

private theorem ok_root_2_3_3_b22_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.l.r.v).add T3_2.r.r.v).add T4_3.r.r.v).add T5_3.l.r.v) T1_6.r.r T2_11.l.r T3_2.r.r T4_3.r.r T5_3.l.r suffix6686 = some suffix6702 := by decide +kernel

private theorem ok_root_2_3_3_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_11.l.v).add T3_2.r.v).add T4_3.r.v).add T5_3.l.v) T1_6.r T2_11.l T3_2.r T4_3.r T5_3.l suffix6351 = some suffix6702 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_6.r T2_11.l T3_2.r T4_3.r T5_3.l suffix6352 = some suffix6702
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6548)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6390)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6387)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6365)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6364)
            · exact ok_root_2_3_3_b22_b0
            · exact ok_root_2_3_3_b22_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6386)
            · exact ok_root_2_3_3_b22_b2
            · exact ok_root_2_3_3_b22_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6388)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6388)
            · exact ok_root_2_3_3_b22_b4
            · exact ok_root_2_3_3_b22_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6389)
            · exact ok_root_2_3_3_b22_b6
            · exact ok_root_2_3_3_b22_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6493)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6433)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6423)
            · exact ok_root_2_3_3_b22_b8
            · exact ok_root_2_3_3_b22_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6466)
            · exact ok_root_2_3_3_b22_b10
            · exact ok_root_2_3_3_b22_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6495)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6494)
            · exact ok_root_2_3_3_b22_b12
            · exact ok_root_2_3_3_b22_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6528)
            · exact ok_root_2_3_3_b22_b14
            · exact ok_root_2_3_3_b22_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6554)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6552)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6550)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6549)
            · exact ok_root_2_3_3_b22_b16
            · exact ok_root_2_3_3_b22_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6551)
            · exact ok_root_2_3_3_b22_b18
            · exact ok_root_2_3_3_b22_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6553)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6553)
            · exact ok_root_2_3_3_b22_b20
            · exact ok_root_2_3_3_b22_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6554)
            · exact ok_root_2_3_3_b22_b22
            · exact ok_root_2_3_3_b22_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6652)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6594)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6586)
            · exact ok_root_2_3_3_b22_b24
            · exact ok_root_2_3_3_b22_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6627)
            · exact ok_root_2_3_3_b22_b26
            · exact ok_root_2_3_3_b22_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6654)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6653)
            · exact ok_root_2_3_3_b22_b28
            · exact ok_root_2_3_3_b22_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6686)
            · exact ok_root_2_3_3_b22_b30
            · exact ok_root_2_3_3_b22_b31

private theorem ok_root_2_3_3_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_11.l.v).add T3_2.r.v).add T4_3.r.v).add T5_3.r.v) T1_6.r T2_11.l T3_2.r T4_3.r T5_3.r suffix6702 = some suffix6707 := by decide +kernel

private theorem ok_root_2_3_3_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_11.r.v).add T3_2.l.v).add T4_3.l.v).add T5_3.l.v) T1_6.r T2_11.r T3_2.l T4_3.l T5_3.l suffix6707 = some suffix6771 := by decide +kernel

private theorem ok_root_2_3_3_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_11.r.v).add T3_2.l.v).add T4_3.l.v).add T5_3.r.v) T1_6.r T2_11.r T3_2.l T4_3.l T5_3.r suffix6771 = some suffix6772 := by decide +kernel

private theorem ok_root_2_3_3_b26_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.r.l.v).add T3_2.l.l.v).add T4_3.r.l.v).add T5_3.l.l.v) T1_6.r.l T2_11.r.l T3_2.l.l T4_3.r.l T5_3.l.l suffix6773 = some suffix6774 := by decide +kernel

private theorem ok_root_2_3_3_b26_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.r.l.v).add T3_2.l.l.v).add T4_3.r.l.v).add T5_3.l.r.v) T1_6.r.l T2_11.r.l T3_2.l.l T4_3.r.l T5_3.l.r suffix6774 = some suffix6775 := by decide +kernel

private theorem ok_root_2_3_3_b26_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.r.l.v).add T3_2.l.l.v).add T4_3.r.r.v).add T5_3.l.l.v) T1_6.r.l T2_11.r.l T3_2.l.l T4_3.r.r T5_3.l.l suffix6775 = some suffix6776 := by decide +kernel

private theorem ok_root_2_3_3_b26_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.r.l.v).add T3_2.l.l.v).add T4_3.r.r.v).add T5_3.l.r.v) T1_6.r.l T2_11.r.l T3_2.l.l T4_3.r.r T5_3.l.r suffix6776 = some suffix6777 := by decide +kernel

private theorem ok_root_2_3_3_b26_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.r.l.v).add T3_2.l.r.v).add T4_3.r.l.v).add T5_3.l.l.v) T1_6.r.l T2_11.r.l T3_2.l.r T4_3.r.l T5_3.l.l suffix6777 = some suffix6808 := by decide +kernel

private theorem ok_root_2_3_3_b26_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.r.l.v).add T3_2.l.r.v).add T4_3.r.l.v).add T5_3.l.r.v) T1_6.r.l T2_11.r.l T3_2.l.r T4_3.r.l T5_3.l.r suffix6808 = some suffix6817 := by decide +kernel

private theorem ok_root_2_3_3_b26_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.r.l.v).add T3_2.l.r.v).add T4_3.r.r.v).add T5_3.l.l.v) T1_6.r.l T2_11.r.l T3_2.l.r T4_3.r.r T5_3.l.l suffix6817 = some suffix6847 := by decide +kernel

private theorem ok_root_2_3_3_b26_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.r.l.v).add T3_2.l.r.v).add T4_3.r.r.v).add T5_3.l.r.v) T1_6.r.l T2_11.r.l T3_2.l.r T4_3.r.r T5_3.l.r suffix6847 = some suffix6858 := by decide +kernel

private theorem ok_root_2_3_3_b26_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.r.r.v).add T3_2.l.l.v).add T4_3.r.l.v).add T5_3.l.l.v) T1_6.r.l T2_11.r.r T3_2.l.l T4_3.r.l T5_3.l.l suffix6858 = some suffix6859 := by decide +kernel

private theorem ok_root_2_3_3_b26_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.r.r.v).add T3_2.l.l.v).add T4_3.r.l.v).add T5_3.l.r.v) T1_6.r.l T2_11.r.r T3_2.l.l T4_3.r.l T5_3.l.r suffix6859 = some suffix6859 := by decide +kernel

private theorem ok_root_2_3_3_b26_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.r.r.v).add T3_2.l.l.v).add T4_3.r.r.v).add T5_3.l.l.v) T1_6.r.l T2_11.r.r T3_2.l.l T4_3.r.r T5_3.l.l suffix6859 = some suffix6860 := by decide +kernel

private theorem ok_root_2_3_3_b26_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.r.r.v).add T3_2.l.l.v).add T4_3.r.r.v).add T5_3.l.r.v) T1_6.r.l T2_11.r.r T3_2.l.l T4_3.r.r T5_3.l.r suffix6860 = some suffix6860 := by decide +kernel

private theorem ok_root_2_3_3_b26_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.r.r.v).add T3_2.l.r.v).add T4_3.r.l.v).add T5_3.l.l.v) T1_6.r.l T2_11.r.r T3_2.l.r T4_3.r.l T5_3.l.l suffix6860 = some suffix6861 := by decide +kernel

private theorem ok_root_2_3_3_b26_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.r.r.v).add T3_2.l.r.v).add T4_3.r.l.v).add T5_3.l.r.v) T1_6.r.l T2_11.r.r T3_2.l.r T4_3.r.l T5_3.l.r suffix6861 = some suffix6862 := by decide +kernel

private theorem ok_root_2_3_3_b26_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.r.r.v).add T3_2.l.r.v).add T4_3.r.r.v).add T5_3.l.l.v) T1_6.r.l T2_11.r.r T3_2.l.r T4_3.r.r T5_3.l.l suffix6862 = some suffix6863 := by decide +kernel

private theorem ok_root_2_3_3_b26_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.r.r.v).add T3_2.l.r.v).add T4_3.r.r.v).add T5_3.l.r.v) T1_6.r.l T2_11.r.r T3_2.l.r T4_3.r.r T5_3.l.r suffix6863 = some suffix6864 := by decide +kernel

private theorem ok_root_2_3_3_b26_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.r.l.v).add T3_2.l.l.v).add T4_3.r.l.v).add T5_3.l.l.v) T1_6.r.r T2_11.r.l T3_2.l.l T4_3.r.l T5_3.l.l suffix6864 = some suffix6865 := by decide +kernel

private theorem ok_root_2_3_3_b26_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.r.l.v).add T3_2.l.l.v).add T4_3.r.l.v).add T5_3.l.r.v) T1_6.r.r T2_11.r.l T3_2.l.l T4_3.r.l T5_3.l.r suffix6865 = some suffix6866 := by decide +kernel

private theorem ok_root_2_3_3_b26_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.r.l.v).add T3_2.l.l.v).add T4_3.r.r.v).add T5_3.l.l.v) T1_6.r.r T2_11.r.l T3_2.l.l T4_3.r.r T5_3.l.l suffix6866 = some suffix6867 := by decide +kernel

private theorem ok_root_2_3_3_b26_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.r.l.v).add T3_2.l.l.v).add T4_3.r.r.v).add T5_3.l.r.v) T1_6.r.r T2_11.r.l T3_2.l.l T4_3.r.r T5_3.l.r suffix6867 = some suffix6868 := by decide +kernel

private theorem ok_root_2_3_3_b26_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.r.l.v).add T3_2.l.r.v).add T4_3.r.l.v).add T5_3.l.l.v) T1_6.r.r T2_11.r.l T3_2.l.r T4_3.r.l T5_3.l.l suffix6868 = some suffix6901 := by decide +kernel

private theorem ok_root_2_3_3_b26_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.r.l.v).add T3_2.l.r.v).add T4_3.r.l.v).add T5_3.l.r.v) T1_6.r.r T2_11.r.l T3_2.l.r T4_3.r.l T5_3.l.r suffix6901 = some suffix6918 := by decide +kernel

private theorem ok_root_2_3_3_b26_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.r.l.v).add T3_2.l.r.v).add T4_3.r.r.v).add T5_3.l.l.v) T1_6.r.r T2_11.r.l T3_2.l.r T4_3.r.r T5_3.l.l suffix6918 = some suffix6951 := by decide +kernel

private theorem ok_root_2_3_3_b26_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.r.l.v).add T3_2.l.r.v).add T4_3.r.r.v).add T5_3.l.r.v) T1_6.r.r T2_11.r.l T3_2.l.r T4_3.r.r T5_3.l.r suffix6951 = some suffix6976 := by decide +kernel

private theorem ok_root_2_3_3_b26_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.r.r.v).add T3_2.l.l.v).add T4_3.r.l.v).add T5_3.l.l.v) T1_6.r.r T2_11.r.r T3_2.l.l T4_3.r.l T5_3.l.l suffix6976 = some suffix6977 := by decide +kernel

private theorem ok_root_2_3_3_b26_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.r.r.v).add T3_2.l.l.v).add T4_3.r.l.v).add T5_3.l.r.v) T1_6.r.r T2_11.r.r T3_2.l.l T4_3.r.l T5_3.l.r suffix6977 = some suffix6978 := by decide +kernel

private theorem ok_root_2_3_3_b26_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.r.r.v).add T3_2.l.l.v).add T4_3.r.r.v).add T5_3.l.l.v) T1_6.r.r T2_11.r.r T3_2.l.l T4_3.r.r T5_3.l.l suffix6978 = some suffix6979 := by decide +kernel

private theorem ok_root_2_3_3_b26_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.r.r.v).add T3_2.l.l.v).add T4_3.r.r.v).add T5_3.l.r.v) T1_6.r.r T2_11.r.r T3_2.l.l T4_3.r.r T5_3.l.r suffix6979 = some suffix6979 := by decide +kernel

private theorem ok_root_2_3_3_b26_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.r.r.v).add T3_2.l.r.v).add T4_3.r.l.v).add T5_3.l.l.v) T1_6.r.r T2_11.r.r T3_2.l.r T4_3.r.l T5_3.l.l suffix6979 = some suffix7012 := by decide +kernel

private theorem ok_root_2_3_3_b26_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.r.r.v).add T3_2.l.r.v).add T4_3.r.l.v).add T5_3.l.r.v) T1_6.r.r T2_11.r.r T3_2.l.r T4_3.r.l T5_3.l.r suffix7012 = some suffix7013 := by decide +kernel

private theorem ok_root_2_3_3_b26_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.r.r.v).add T3_2.l.r.v).add T4_3.r.r.v).add T5_3.l.l.v) T1_6.r.r T2_11.r.r T3_2.l.r T4_3.r.r T5_3.l.l suffix7013 = some suffix7043 := by decide +kernel

private theorem ok_root_2_3_3_b26_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.r.r.v).add T3_2.l.r.v).add T4_3.r.r.v).add T5_3.l.r.v) T1_6.r.r T2_11.r.r T3_2.l.r T4_3.r.r T5_3.l.r suffix7043 = some suffix7044 := by decide +kernel

private theorem ok_root_2_3_3_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_11.r.v).add T3_2.l.v).add T4_3.r.v).add T5_3.l.v) T1_6.r T2_11.r T3_2.l T4_3.r T5_3.l suffix6772 = some suffix7044 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_6.r T2_11.r T3_2.l T4_3.r T5_3.l suffix6773 = some suffix7044
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6864)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6858)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6777)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6775)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6774)
            · exact ok_root_2_3_3_b26_b0
            · exact ok_root_2_3_3_b26_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6776)
            · exact ok_root_2_3_3_b26_b2
            · exact ok_root_2_3_3_b26_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6817)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6808)
            · exact ok_root_2_3_3_b26_b4
            · exact ok_root_2_3_3_b26_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6847)
            · exact ok_root_2_3_3_b26_b6
            · exact ok_root_2_3_3_b26_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6860)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6859)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6859)
            · exact ok_root_2_3_3_b26_b8
            · exact ok_root_2_3_3_b26_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6860)
            · exact ok_root_2_3_3_b26_b10
            · exact ok_root_2_3_3_b26_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6862)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6861)
            · exact ok_root_2_3_3_b26_b12
            · exact ok_root_2_3_3_b26_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6863)
            · exact ok_root_2_3_3_b26_b14
            · exact ok_root_2_3_3_b26_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6976)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6868)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6866)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6865)
            · exact ok_root_2_3_3_b26_b16
            · exact ok_root_2_3_3_b26_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6867)
            · exact ok_root_2_3_3_b26_b18
            · exact ok_root_2_3_3_b26_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6918)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6901)
            · exact ok_root_2_3_3_b26_b20
            · exact ok_root_2_3_3_b26_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6951)
            · exact ok_root_2_3_3_b26_b22
            · exact ok_root_2_3_3_b26_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6979)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6978)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6977)
            · exact ok_root_2_3_3_b26_b24
            · exact ok_root_2_3_3_b26_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6979)
            · exact ok_root_2_3_3_b26_b26
            · exact ok_root_2_3_3_b26_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7013)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7012)
            · exact ok_root_2_3_3_b26_b28
            · exact ok_root_2_3_3_b26_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7043)
            · exact ok_root_2_3_3_b26_b30
            · exact ok_root_2_3_3_b26_b31

private theorem ok_root_2_3_3_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_11.r.v).add T3_2.l.v).add T4_3.r.v).add T5_3.r.v) T1_6.r T2_11.r T3_2.l T4_3.r T5_3.r suffix7044 = some suffix7049 := by decide +kernel

private theorem ok_root_2_3_3_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_11.r.v).add T3_2.r.v).add T4_3.l.v).add T5_3.l.v) T1_6.r T2_11.r T3_2.r T4_3.l T5_3.l suffix7049 = some suffix7086 := by decide +kernel

private theorem ok_root_2_3_3_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_11.r.v).add T3_2.r.v).add T4_3.l.v).add T5_3.r.v) T1_6.r T2_11.r T3_2.r T4_3.l T5_3.r suffix7086 = some suffix7087 := by decide +kernel

private theorem ok_root_2_3_3_b30_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.r.l.v).add T3_2.r.l.v).add T4_3.r.l.v).add T5_3.l.l.v) T1_6.r.l T2_11.r.l T3_2.r.l T4_3.r.l T5_3.l.l suffix7088 = some suffix7121 := by decide +kernel

private theorem ok_root_2_3_3_b30_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.r.l.v).add T3_2.r.l.v).add T4_3.r.l.v).add T5_3.l.r.v) T1_6.r.l T2_11.r.l T3_2.r.l T4_3.r.l T5_3.l.r suffix7121 = some suffix7140 := by decide +kernel

private theorem ok_root_2_3_3_b30_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.r.l.v).add T3_2.r.l.v).add T4_3.r.r.v).add T5_3.l.l.v) T1_6.r.l T2_11.r.l T3_2.r.l T4_3.r.r T5_3.l.l suffix7140 = some suffix7173 := by decide +kernel

private theorem ok_root_2_3_3_b30_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.r.l.v).add T3_2.r.l.v).add T4_3.r.r.v).add T5_3.l.r.v) T1_6.r.l T2_11.r.l T3_2.r.l T4_3.r.r T5_3.l.r suffix7173 = some suffix7204 := by decide +kernel

private theorem ok_root_2_3_3_b30_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.r.l.v).add T3_2.r.r.v).add T4_3.r.l.v).add T5_3.l.l.v) T1_6.r.l T2_11.r.l T3_2.r.r T4_3.r.l T5_3.l.l suffix7204 = some suffix7236 := by decide +kernel

private theorem ok_root_2_3_3_b30_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.r.l.v).add T3_2.r.r.v).add T4_3.r.l.v).add T5_3.l.r.v) T1_6.r.l T2_11.r.l T3_2.r.r T4_3.r.l T5_3.l.r suffix7236 = some suffix7237 := by decide +kernel

private theorem ok_root_2_3_3_b30_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.r.l.v).add T3_2.r.r.v).add T4_3.r.r.v).add T5_3.l.l.v) T1_6.r.l T2_11.r.l T3_2.r.r T4_3.r.r T5_3.l.l suffix7237 = some suffix7270 := by decide +kernel

private theorem ok_root_2_3_3_b30_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.r.l.v).add T3_2.r.r.v).add T4_3.r.r.v).add T5_3.l.r.v) T1_6.r.l T2_11.r.l T3_2.r.r T4_3.r.r T5_3.l.r suffix7270 = some suffix7302 := by decide +kernel

private theorem ok_root_2_3_3_b30_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.r.r.v).add T3_2.r.l.v).add T4_3.r.l.v).add T5_3.l.l.v) T1_6.r.l T2_11.r.r T3_2.r.l T4_3.r.l T5_3.l.l suffix7302 = some suffix7334 := by decide +kernel

private theorem ok_root_2_3_3_b30_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.r.r.v).add T3_2.r.l.v).add T4_3.r.l.v).add T5_3.l.r.v) T1_6.r.l T2_11.r.r T3_2.r.l T4_3.r.l T5_3.l.r suffix7334 = some suffix7335 := by decide +kernel

private theorem ok_root_2_3_3_b30_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.r.r.v).add T3_2.r.l.v).add T4_3.r.r.v).add T5_3.l.l.v) T1_6.r.l T2_11.r.r T3_2.r.l T4_3.r.r T5_3.l.l suffix7335 = some suffix7366 := by decide +kernel

private theorem ok_root_2_3_3_b30_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.r.r.v).add T3_2.r.l.v).add T4_3.r.r.v).add T5_3.l.r.v) T1_6.r.l T2_11.r.r T3_2.r.l T4_3.r.r T5_3.l.r suffix7366 = some suffix7383 := by decide +kernel

private theorem ok_root_2_3_3_b30_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.r.r.v).add T3_2.r.r.v).add T4_3.r.l.v).add T5_3.l.l.v) T1_6.r.l T2_11.r.r T3_2.r.r T4_3.r.l T5_3.l.l suffix7383 = some suffix7415 := by decide +kernel

private theorem ok_root_2_3_3_b30_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.r.r.v).add T3_2.r.r.v).add T4_3.r.l.v).add T5_3.l.r.v) T1_6.r.l T2_11.r.r T3_2.r.r T4_3.r.l T5_3.l.r suffix7415 = some suffix7416 := by decide +kernel

private theorem ok_root_2_3_3_b30_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.r.r.v).add T3_2.r.r.v).add T4_3.r.r.v).add T5_3.l.l.v) T1_6.r.l T2_11.r.r T3_2.r.r T4_3.r.r T5_3.l.l suffix7416 = some suffix7449 := by decide +kernel

private theorem ok_root_2_3_3_b30_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.r.r.v).add T3_2.r.r.v).add T4_3.r.r.v).add T5_3.l.r.v) T1_6.r.l T2_11.r.r T3_2.r.r T4_3.r.r T5_3.l.r suffix7449 = some suffix7480 := by decide +kernel

private theorem ok_root_2_3_3_b30_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.r.l.v).add T3_2.r.l.v).add T4_3.r.l.v).add T5_3.l.l.v) T1_6.r.r T2_11.r.l T3_2.r.l T4_3.r.l T5_3.l.l suffix7480 = some suffix7513 := by decide +kernel

private theorem ok_root_2_3_3_b30_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.r.l.v).add T3_2.r.l.v).add T4_3.r.l.v).add T5_3.l.r.v) T1_6.r.r T2_11.r.l T3_2.r.l T4_3.r.l T5_3.l.r suffix7513 = some suffix7538 := by decide +kernel

private theorem ok_root_2_3_3_b30_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.r.l.v).add T3_2.r.l.v).add T4_3.r.r.v).add T5_3.l.l.v) T1_6.r.r T2_11.r.l T3_2.r.l T4_3.r.r T5_3.l.l suffix7538 = some suffix7571 := by decide +kernel

private theorem ok_root_2_3_3_b30_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.r.l.v).add T3_2.r.l.v).add T4_3.r.r.v).add T5_3.l.r.v) T1_6.r.r T2_11.r.l T3_2.r.l T4_3.r.r T5_3.l.r suffix7571 = some suffix7604 := by decide +kernel

private theorem ok_root_2_3_3_b30_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.r.l.v).add T3_2.r.r.v).add T4_3.r.l.v).add T5_3.l.l.v) T1_6.r.r T2_11.r.l T3_2.r.r T4_3.r.l T5_3.l.l suffix7604 = some suffix7637 := by decide +kernel

private theorem ok_root_2_3_3_b30_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.r.l.v).add T3_2.r.r.v).add T4_3.r.l.v).add T5_3.l.r.v) T1_6.r.r T2_11.r.l T3_2.r.r T4_3.r.l T5_3.l.r suffix7637 = some suffix7638 := by decide +kernel

private theorem ok_root_2_3_3_b30_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.r.l.v).add T3_2.r.r.v).add T4_3.r.r.v).add T5_3.l.l.v) T1_6.r.r T2_11.r.l T3_2.r.r T4_3.r.r T5_3.l.l suffix7638 = some suffix7671 := by decide +kernel

private theorem ok_root_2_3_3_b30_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.r.l.v).add T3_2.r.r.v).add T4_3.r.r.v).add T5_3.l.r.v) T1_6.r.r T2_11.r.l T3_2.r.r T4_3.r.r T5_3.l.r suffix7671 = some suffix7704 := by decide +kernel

private theorem ok_root_2_3_3_b30_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.r.r.v).add T3_2.r.l.v).add T4_3.r.l.v).add T5_3.l.l.v) T1_6.r.r T2_11.r.r T3_2.r.l T4_3.r.l T5_3.l.l suffix7704 = some suffix7737 := by decide +kernel

private theorem ok_root_2_3_3_b30_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.r.r.v).add T3_2.r.l.v).add T4_3.r.l.v).add T5_3.l.r.v) T1_6.r.r T2_11.r.r T3_2.r.l T4_3.r.l T5_3.l.r suffix7737 = some suffix7738 := by decide +kernel

private theorem ok_root_2_3_3_b30_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.r.r.v).add T3_2.r.l.v).add T4_3.r.r.v).add T5_3.l.l.v) T1_6.r.r T2_11.r.r T3_2.r.l T4_3.r.r T5_3.l.l suffix7738 = some suffix7771 := by decide +kernel

private theorem ok_root_2_3_3_b30_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.r.r.v).add T3_2.r.l.v).add T4_3.r.r.v).add T5_3.l.r.v) T1_6.r.r T2_11.r.r T3_2.r.l T4_3.r.r T5_3.l.r suffix7771 = some suffix7804 := by decide +kernel

private theorem ok_root_2_3_3_b30_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.r.r.v).add T3_2.r.r.v).add T4_3.r.l.v).add T5_3.l.l.v) T1_6.r.r T2_11.r.r T3_2.r.r T4_3.r.l T5_3.l.l suffix7804 = some suffix7837 := by decide +kernel

private theorem ok_root_2_3_3_b30_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.r.r.v).add T3_2.r.r.v).add T4_3.r.l.v).add T5_3.l.r.v) T1_6.r.r T2_11.r.r T3_2.r.r T4_3.r.l T5_3.l.r suffix7837 = some suffix7838 := by decide +kernel

private theorem ok_root_2_3_3_b30_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.r.r.v).add T3_2.r.r.v).add T4_3.r.r.v).add T5_3.l.l.v) T1_6.r.r T2_11.r.r T3_2.r.r T4_3.r.r T5_3.l.l suffix7838 = some suffix7871 := by decide +kernel

private theorem ok_root_2_3_3_b30_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.r.r.v).add T3_2.r.r.v).add T4_3.r.r.v).add T5_3.l.r.v) T1_6.r.r T2_11.r.r T3_2.r.r T4_3.r.r T5_3.l.r suffix7871 = some suffix7904 := by decide +kernel

private theorem ok_root_2_3_3_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_11.r.v).add T3_2.r.v).add T4_3.r.v).add T5_3.l.v) T1_6.r T2_11.r T3_2.r T4_3.r T5_3.l suffix7087 = some suffix7904 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_6.r T2_11.r T3_2.r T4_3.r T5_3.l suffix7088 = some suffix7904
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7480)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7302)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7204)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7140)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7121)
            · exact ok_root_2_3_3_b30_b0
            · exact ok_root_2_3_3_b30_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7173)
            · exact ok_root_2_3_3_b30_b2
            · exact ok_root_2_3_3_b30_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7237)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7236)
            · exact ok_root_2_3_3_b30_b4
            · exact ok_root_2_3_3_b30_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7270)
            · exact ok_root_2_3_3_b30_b6
            · exact ok_root_2_3_3_b30_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7383)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7335)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7334)
            · exact ok_root_2_3_3_b30_b8
            · exact ok_root_2_3_3_b30_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7366)
            · exact ok_root_2_3_3_b30_b10
            · exact ok_root_2_3_3_b30_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7416)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7415)
            · exact ok_root_2_3_3_b30_b12
            · exact ok_root_2_3_3_b30_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7449)
            · exact ok_root_2_3_3_b30_b14
            · exact ok_root_2_3_3_b30_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7704)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7604)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7538)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7513)
            · exact ok_root_2_3_3_b30_b16
            · exact ok_root_2_3_3_b30_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7571)
            · exact ok_root_2_3_3_b30_b18
            · exact ok_root_2_3_3_b30_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7638)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7637)
            · exact ok_root_2_3_3_b30_b20
            · exact ok_root_2_3_3_b30_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7671)
            · exact ok_root_2_3_3_b30_b22
            · exact ok_root_2_3_3_b30_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7804)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7738)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7737)
            · exact ok_root_2_3_3_b30_b24
            · exact ok_root_2_3_3_b30_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7771)
            · exact ok_root_2_3_3_b30_b26
            · exact ok_root_2_3_3_b30_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7838)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7837)
            · exact ok_root_2_3_3_b30_b28
            · exact ok_root_2_3_3_b30_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7871)
            · exact ok_root_2_3_3_b30_b30
            · exact ok_root_2_3_3_b30_b31

private theorem ok_root_2_3_3_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_11.r.v).add T3_2.r.v).add T4_3.r.v).add T5_3.r.v) T1_6.r T2_11.r T3_2.r T4_3.r T5_3.r suffix7904 = some suffix7917 := by decide +kernel

private theorem ok_root_2_3_3 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_6.v).add T2_11.v).add T3_2.v).add T4_3.v).add T5_3.v) T1_6 T2_11 T3_2 T4_3 T5_3 suffix5542 = some suffix7917 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_6 T2_11 T3_2 T4_3 T5_3 suffix5543 = some suffix7917
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5922)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5804)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5658)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5550)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5550)
            · exact ok_root_2_3_3_b0
            · exact ok_root_2_3_3_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5657)
            · exact ok_root_2_3_3_b2
            · exact ok_root_2_3_3_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5661)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5661)
            · exact ok_root_2_3_3_b4
            · exact ok_root_2_3_3_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5802)
            · exact ok_root_2_3_3_b6
            · exact ok_root_2_3_3_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5832)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5808)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5808)
            · exact ok_root_2_3_3_b8
            · exact ok_root_2_3_3_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5832)
            · exact ok_root_2_3_3_b10
            · exact ok_root_2_3_3_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5836)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5836)
            · exact ok_root_2_3_3_b12
            · exact ok_root_2_3_3_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5919)
            · exact ok_root_2_3_3_b14
            · exact ok_root_2_3_3_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6707)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6342)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6013)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6012)
            · exact ok_root_2_3_3_b16
            · exact ok_root_2_3_3_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6339)
            · exact ok_root_2_3_3_b18
            · exact ok_root_2_3_3_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6351)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6351)
            · exact ok_root_2_3_3_b20
            · exact ok_root_2_3_3_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6702)
            · exact ok_root_2_3_3_b22
            · exact ok_root_2_3_3_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7049)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6772)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6771)
            · exact ok_root_2_3_3_b24
            · exact ok_root_2_3_3_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7044)
            · exact ok_root_2_3_3_b26
            · exact ok_root_2_3_3_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7087)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7086)
            · exact ok_root_2_3_3_b28
            · exact ok_root_2_3_3_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7904)
            · exact ok_root_2_3_3_b30
            · exact ok_root_2_3_3_b31

private theorem ok_root_2_3_4 : run_root_2_3 T5_4 suffix7917 = some suffix7918 := by decide +kernel

private theorem ok_root_2_3_5 : run_root_2_3 T5_5 suffix7918 = some suffix7918 := by decide +kernel

private theorem ok_root_2_3_6 : run_root_2_3 T5_6 suffix7918 = some suffix7918 := by decide +kernel

private theorem ok_root_2_3_7 : run_root_2_3 T5_7 suffix7918 = some suffix7918 := by decide +kernel

private theorem ok_root_2_3_8 : run_root_2_3 T5_8 suffix7918 = some suffix7918 := by decide +kernel

private theorem ok_root_2_3_9 : run_root_2_3 T5_9 suffix7918 = some suffix7918 := by decide +kernel

private theorem ok_root_2_3_10 : run_root_2_3 T5_10 suffix7918 = some suffix7918 := by decide +kernel

private theorem ok_root_2_3_11 : run_root_2_3 T5_11 suffix7918 = some suffix7918 := by decide +kernel

private theorem ok_root_2_3 : run_root_2 T4_3 suffix342 = some suffix7918 := by
  have h12 : allH [] run_root_2_3 suffix7918 = some suffix7918 := rfl
  have h11 := prepend (f := run_root_2_3) ok_root_2_3_11 h12
  have h10 := prepend (f := run_root_2_3) ok_root_2_3_10 h11
  have h9 := prepend (f := run_root_2_3) ok_root_2_3_9 h10
  have h8 := prepend (f := run_root_2_3) ok_root_2_3_8 h9
  have h7 := prepend (f := run_root_2_3) ok_root_2_3_7 h8
  have h6 := prepend (f := run_root_2_3) ok_root_2_3_6 h7
  have h5 := prepend (f := run_root_2_3) ok_root_2_3_5 h6
  have h4 := prepend (f := run_root_2_3) ok_root_2_3_4 h5
  have h3 := prepend (f := run_root_2_3) ok_root_2_3_3 h4
  have h2 := prepend (f := run_root_2_3) ok_root_2_3_2 h3
  have h1 := prepend (f := run_root_2_3) ok_root_2_3_1 h2
  have h0 := prepend (f := run_root_2_3) ok_root_2_3_0 h1
  exact h0

private noncomputable def run_root_2_4 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_6.v).add T2_11.v).add T3_2.v).add T4_4.v).add v.v) T1_6 T2_11 T3_2 T4_4 v

private theorem ok_root_2_4_0 : run_root_2_4 T5_0 suffix7918 = some suffix7918 := by decide +kernel

private theorem ok_root_2_4_1 : run_root_2_4 T5_1 suffix7918 = some suffix7919 := by decide +kernel

private theorem ok_root_2_4_2_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_11.l.v).add T3_2.l.v).add T4_4.l.v).add T5_2.l.v) T1_6.l T2_11.l T3_2.l T4_4.l T5_2.l suffix7920 = some suffix7921 := by decide +kernel

private theorem ok_root_2_4_2_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_11.l.v).add T3_2.l.v).add T4_4.l.v).add T5_2.r.v) T1_6.l T2_11.l T3_2.l T4_4.l T5_2.r suffix7921 = some suffix7929 := by decide +kernel

private theorem ok_root_2_4_2_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_11.l.v).add T3_2.l.v).add T4_4.r.v).add T5_2.l.v) T1_6.l T2_11.l T3_2.l T4_4.r T5_2.l suffix7929 = some suffix7929 := by decide +kernel

private theorem ok_root_2_4_2_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_11.l.v).add T3_2.l.v).add T4_4.r.v).add T5_2.r.v) T1_6.l T2_11.l T3_2.l T4_4.r T5_2.r suffix7929 = some suffix7929 := by decide +kernel

private theorem ok_root_2_4_2_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_11.l.v).add T3_2.r.v).add T4_4.l.v).add T5_2.l.v) T1_6.l T2_11.l T3_2.r T4_4.l T5_2.l suffix7929 = some suffix7930 := by decide +kernel

private theorem ok_root_2_4_2_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_11.l.v).add T3_2.r.v).add T4_4.l.v).add T5_2.r.v) T1_6.l T2_11.l T3_2.r T4_4.l T5_2.r suffix7930 = some suffix7947 := by decide +kernel

private theorem ok_root_2_4_2_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_11.l.v).add T3_2.r.v).add T4_4.r.v).add T5_2.l.v) T1_6.l T2_11.l T3_2.r T4_4.r T5_2.l suffix7947 = some suffix7947 := by decide +kernel

private theorem ok_root_2_4_2_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_11.l.v).add T3_2.r.v).add T4_4.r.v).add T5_2.r.v) T1_6.l T2_11.l T3_2.r T4_4.r T5_2.r suffix7947 = some suffix7948 := by decide +kernel

private theorem ok_root_2_4_2_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_11.r.v).add T3_2.l.v).add T4_4.l.v).add T5_2.l.v) T1_6.l T2_11.r T3_2.l T4_4.l T5_2.l suffix7948 = some suffix7948 := by decide +kernel

private theorem ok_root_2_4_2_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_11.r.v).add T3_2.l.v).add T4_4.l.v).add T5_2.r.v) T1_6.l T2_11.r T3_2.l T4_4.l T5_2.r suffix7948 = some suffix7951 := by decide +kernel

private theorem ok_root_2_4_2_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_11.r.v).add T3_2.l.v).add T4_4.r.v).add T5_2.l.v) T1_6.l T2_11.r T3_2.l T4_4.r T5_2.l suffix7951 = some suffix7951 := by decide +kernel

private theorem ok_root_2_4_2_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_11.r.v).add T3_2.l.v).add T4_4.r.v).add T5_2.r.v) T1_6.l T2_11.r T3_2.l T4_4.r T5_2.r suffix7951 = some suffix7951 := by decide +kernel

private theorem ok_root_2_4_2_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_11.r.v).add T3_2.r.v).add T4_4.l.v).add T5_2.l.v) T1_6.l T2_11.r T3_2.r T4_4.l T5_2.l suffix7951 = some suffix7952 := by decide +kernel

private theorem ok_root_2_4_2_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_11.r.v).add T3_2.r.v).add T4_4.l.v).add T5_2.r.v) T1_6.l T2_11.r T3_2.r T4_4.l T5_2.r suffix7952 = some suffix7968 := by decide +kernel

private theorem ok_root_2_4_2_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_11.r.v).add T3_2.r.v).add T4_4.r.v).add T5_2.l.v) T1_6.l T2_11.r T3_2.r T4_4.r T5_2.l suffix7968 = some suffix7968 := by decide +kernel

private theorem ok_root_2_4_2_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_11.r.v).add T3_2.r.v).add T4_4.r.v).add T5_2.r.v) T1_6.l T2_11.r T3_2.r T4_4.r T5_2.r suffix7968 = some suffix7969 := by decide +kernel

private theorem ok_root_2_4_2_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_11.l.v).add T3_2.l.v).add T4_4.l.v).add T5_2.l.v) T1_6.r T2_11.l T3_2.l T4_4.l T5_2.l suffix7969 = some suffix7970 := by decide +kernel

private theorem ok_root_2_4_2_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_11.l.v).add T3_2.l.v).add T4_4.l.v).add T5_2.r.v) T1_6.r T2_11.l T3_2.l T4_4.l T5_2.r suffix7970 = some suffix7983 := by decide +kernel

private theorem ok_root_2_4_2_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_11.l.v).add T3_2.l.v).add T4_4.r.v).add T5_2.l.v) T1_6.r T2_11.l T3_2.l T4_4.r T5_2.l suffix7983 = some suffix7983 := by decide +kernel

private theorem ok_root_2_4_2_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_11.l.v).add T3_2.l.v).add T4_4.r.v).add T5_2.r.v) T1_6.r T2_11.l T3_2.l T4_4.r T5_2.r suffix7983 = some suffix7984 := by decide +kernel

private theorem ok_root_2_4_2_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_11.l.v).add T3_2.r.v).add T4_4.l.v).add T5_2.l.v) T1_6.r T2_11.l T3_2.r T4_4.l T5_2.l suffix7984 = some suffix7985 := by decide +kernel

private theorem ok_root_2_4_2_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_11.l.v).add T3_2.r.v).add T4_4.l.v).add T5_2.r.v) T1_6.r T2_11.l T3_2.r T4_4.l T5_2.r suffix7985 = some suffix8100 := by decide +kernel

private theorem ok_root_2_4_2_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_11.l.v).add T3_2.r.v).add T4_4.r.v).add T5_2.l.v) T1_6.r T2_11.l T3_2.r T4_4.r T5_2.l suffix8100 = some suffix8100 := by decide +kernel

private theorem ok_root_2_4_2_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_11.l.v).add T3_2.r.v).add T4_4.r.v).add T5_2.r.v) T1_6.r T2_11.l T3_2.r T4_4.r T5_2.r suffix8100 = some suffix8101 := by decide +kernel

private theorem ok_root_2_4_2_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_11.r.v).add T3_2.l.v).add T4_4.l.v).add T5_2.l.v) T1_6.r T2_11.r T3_2.l T4_4.l T5_2.l suffix8101 = some suffix8102 := by decide +kernel

private theorem ok_root_2_4_2_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_11.r.v).add T3_2.l.v).add T4_4.l.v).add T5_2.r.v) T1_6.r T2_11.r T3_2.l T4_4.l T5_2.r suffix8102 = some suffix8115 := by decide +kernel

private theorem ok_root_2_4_2_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_11.r.v).add T3_2.l.v).add T4_4.r.v).add T5_2.l.v) T1_6.r T2_11.r T3_2.l T4_4.r T5_2.l suffix8115 = some suffix8115 := by decide +kernel

private theorem ok_root_2_4_2_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_11.r.v).add T3_2.l.v).add T4_4.r.v).add T5_2.r.v) T1_6.r T2_11.r T3_2.l T4_4.r T5_2.r suffix8115 = some suffix8115 := by decide +kernel

private theorem ok_root_2_4_2_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_11.r.v).add T3_2.r.v).add T4_4.l.v).add T5_2.l.v) T1_6.r T2_11.r T3_2.r T4_4.l T5_2.l suffix8115 = some suffix8116 := by decide +kernel

private theorem ok_root_2_4_2_b29_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.r.l.v).add T3_2.r.l.v).add T4_4.l.l.v).add T5_2.r.l.v) T1_6.r.l T2_11.r.l T3_2.r.l T4_4.l.l T5_2.r.l suffix8117 = some suffix8118 := by decide +kernel

private theorem ok_root_2_4_2_b29_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.r.l.v).add T3_2.r.l.v).add T4_4.l.l.v).add T5_2.r.r.v) T1_6.r.l T2_11.r.l T3_2.r.l T4_4.l.l T5_2.r.r suffix8118 = some suffix8151 := by decide +kernel

private theorem ok_root_2_4_2_b29_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.r.l.v).add T3_2.r.l.v).add T4_4.l.r.v).add T5_2.r.l.v) T1_6.r.l T2_11.r.l T3_2.r.l T4_4.l.r T5_2.r.l suffix8151 = some suffix8152 := by decide +kernel

private theorem ok_root_2_4_2_b29_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.r.l.v).add T3_2.r.l.v).add T4_4.l.r.v).add T5_2.r.r.v) T1_6.r.l T2_11.r.l T3_2.r.l T4_4.l.r T5_2.r.r suffix8152 = some suffix8153 := by decide +kernel

private theorem ok_root_2_4_2_b29_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.r.l.v).add T3_2.r.r.v).add T4_4.l.l.v).add T5_2.r.l.v) T1_6.r.l T2_11.r.l T3_2.r.r T4_4.l.l T5_2.r.l suffix8153 = some suffix8154 := by decide +kernel

private theorem ok_root_2_4_2_b29_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.r.l.v).add T3_2.r.r.v).add T4_4.l.l.v).add T5_2.r.r.v) T1_6.r.l T2_11.r.l T3_2.r.r T4_4.l.l T5_2.r.r suffix8154 = some suffix8187 := by decide +kernel

private theorem ok_root_2_4_2_b29_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.r.l.v).add T3_2.r.r.v).add T4_4.l.r.v).add T5_2.r.l.v) T1_6.r.l T2_11.r.l T3_2.r.r T4_4.l.r T5_2.r.l suffix8187 = some suffix8188 := by decide +kernel

private theorem ok_root_2_4_2_b29_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.r.l.v).add T3_2.r.r.v).add T4_4.l.r.v).add T5_2.r.r.v) T1_6.r.l T2_11.r.l T3_2.r.r T4_4.l.r T5_2.r.r suffix8188 = some suffix8189 := by decide +kernel

private theorem ok_root_2_4_2_b29_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.r.r.v).add T3_2.r.l.v).add T4_4.l.l.v).add T5_2.r.l.v) T1_6.r.l T2_11.r.r T3_2.r.l T4_4.l.l T5_2.r.l suffix8189 = some suffix8190 := by decide +kernel

private theorem ok_root_2_4_2_b29_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.r.r.v).add T3_2.r.l.v).add T4_4.l.l.v).add T5_2.r.r.v) T1_6.r.l T2_11.r.r T3_2.r.l T4_4.l.l T5_2.r.r suffix8190 = some suffix8221 := by decide +kernel

private theorem ok_root_2_4_2_b29_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.r.r.v).add T3_2.r.l.v).add T4_4.l.r.v).add T5_2.r.l.v) T1_6.r.l T2_11.r.r T3_2.r.l T4_4.l.r T5_2.r.l suffix8221 = some suffix8221 := by decide +kernel

private theorem ok_root_2_4_2_b29_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.r.r.v).add T3_2.r.l.v).add T4_4.l.r.v).add T5_2.r.r.v) T1_6.r.l T2_11.r.r T3_2.r.l T4_4.l.r T5_2.r.r suffix8221 = some suffix8222 := by decide +kernel

private theorem ok_root_2_4_2_b29_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.r.r.v).add T3_2.r.r.v).add T4_4.l.l.v).add T5_2.r.l.v) T1_6.r.l T2_11.r.r T3_2.r.r T4_4.l.l T5_2.r.l suffix8222 = some suffix8223 := by decide +kernel

private theorem ok_root_2_4_2_b29_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.r.r.v).add T3_2.r.r.v).add T4_4.l.l.v).add T5_2.r.r.v) T1_6.r.l T2_11.r.r T3_2.r.r T4_4.l.l T5_2.r.r suffix8223 = some suffix8256 := by decide +kernel

private theorem ok_root_2_4_2_b29_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.r.r.v).add T3_2.r.r.v).add T4_4.l.r.v).add T5_2.r.l.v) T1_6.r.l T2_11.r.r T3_2.r.r T4_4.l.r T5_2.r.l suffix8256 = some suffix8257 := by decide +kernel

private theorem ok_root_2_4_2_b29_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.r.r.v).add T3_2.r.r.v).add T4_4.l.r.v).add T5_2.r.r.v) T1_6.r.l T2_11.r.r T3_2.r.r T4_4.l.r T5_2.r.r suffix8257 = some suffix8258 := by decide +kernel

private theorem ok_root_2_4_2_b29_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.r.l.v).add T3_2.r.l.v).add T4_4.l.l.v).add T5_2.r.l.v) T1_6.r.r T2_11.r.l T3_2.r.l T4_4.l.l T5_2.r.l suffix8258 = some suffix8259 := by decide +kernel

private theorem ok_root_2_4_2_b29_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.r.l.v).add T3_2.r.l.v).add T4_4.l.l.v).add T5_2.r.r.v) T1_6.r.r T2_11.r.l T3_2.r.l T4_4.l.l T5_2.r.r suffix8259 = some suffix8292 := by decide +kernel

private theorem ok_root_2_4_2_b29_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.r.l.v).add T3_2.r.l.v).add T4_4.l.r.v).add T5_2.r.l.v) T1_6.r.r T2_11.r.l T3_2.r.l T4_4.l.r T5_2.r.l suffix8292 = some suffix8293 := by decide +kernel

private theorem ok_root_2_4_2_b29_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.r.l.v).add T3_2.r.l.v).add T4_4.l.r.v).add T5_2.r.r.v) T1_6.r.r T2_11.r.l T3_2.r.l T4_4.l.r T5_2.r.r suffix8293 = some suffix8294 := by decide +kernel

private theorem ok_root_2_4_2_b29_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.r.l.v).add T3_2.r.r.v).add T4_4.l.l.v).add T5_2.r.l.v) T1_6.r.r T2_11.r.l T3_2.r.r T4_4.l.l T5_2.r.l suffix8294 = some suffix8295 := by decide +kernel

private theorem ok_root_2_4_2_b29_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.r.l.v).add T3_2.r.r.v).add T4_4.l.l.v).add T5_2.r.r.v) T1_6.r.r T2_11.r.l T3_2.r.r T4_4.l.l T5_2.r.r suffix8295 = some suffix8328 := by decide +kernel

private theorem ok_root_2_4_2_b29_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.r.l.v).add T3_2.r.r.v).add T4_4.l.r.v).add T5_2.r.l.v) T1_6.r.r T2_11.r.l T3_2.r.r T4_4.l.r T5_2.r.l suffix8328 = some suffix8329 := by decide +kernel

private theorem ok_root_2_4_2_b29_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.r.l.v).add T3_2.r.r.v).add T4_4.l.r.v).add T5_2.r.r.v) T1_6.r.r T2_11.r.l T3_2.r.r T4_4.l.r T5_2.r.r suffix8329 = some suffix8358 := by decide +kernel

private theorem ok_root_2_4_2_b29_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.r.r.v).add T3_2.r.l.v).add T4_4.l.l.v).add T5_2.r.l.v) T1_6.r.r T2_11.r.r T3_2.r.l T4_4.l.l T5_2.r.l suffix8358 = some suffix8359 := by decide +kernel

private theorem ok_root_2_4_2_b29_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.r.r.v).add T3_2.r.l.v).add T4_4.l.l.v).add T5_2.r.r.v) T1_6.r.r T2_11.r.r T3_2.r.l T4_4.l.l T5_2.r.r suffix8359 = some suffix8392 := by decide +kernel

private theorem ok_root_2_4_2_b29_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.r.r.v).add T3_2.r.l.v).add T4_4.l.r.v).add T5_2.r.l.v) T1_6.r.r T2_11.r.r T3_2.r.l T4_4.l.r T5_2.r.l suffix8392 = some suffix8393 := by decide +kernel

private theorem ok_root_2_4_2_b29_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.r.r.v).add T3_2.r.l.v).add T4_4.l.r.v).add T5_2.r.r.v) T1_6.r.r T2_11.r.r T3_2.r.l T4_4.l.r T5_2.r.r suffix8393 = some suffix8394 := by decide +kernel

private theorem ok_root_2_4_2_b29_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.r.r.v).add T3_2.r.r.v).add T4_4.l.l.v).add T5_2.r.l.v) T1_6.r.r T2_11.r.r T3_2.r.r T4_4.l.l T5_2.r.l suffix8394 = some suffix8395 := by decide +kernel

private theorem ok_root_2_4_2_b29_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.r.r.v).add T3_2.r.r.v).add T4_4.l.l.v).add T5_2.r.r.v) T1_6.r.r T2_11.r.r T3_2.r.r T4_4.l.l T5_2.r.r suffix8395 = some suffix8428 := by decide +kernel

private theorem ok_root_2_4_2_b29_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.r.r.v).add T3_2.r.r.v).add T4_4.l.r.v).add T5_2.r.l.v) T1_6.r.r T2_11.r.r T3_2.r.r T4_4.l.r T5_2.r.l suffix8428 = some suffix8429 := by decide +kernel

private theorem ok_root_2_4_2_b29_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.r.r.v).add T3_2.r.r.v).add T4_4.l.r.v).add T5_2.r.r.v) T1_6.r.r T2_11.r.r T3_2.r.r T4_4.l.r T5_2.r.r suffix8429 = some suffix8462 := by decide +kernel

private theorem ok_root_2_4_2_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_11.r.v).add T3_2.r.v).add T4_4.l.v).add T5_2.r.v) T1_6.r T2_11.r T3_2.r T4_4.l T5_2.r suffix8116 = some suffix8462 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_6.r T2_11.r T3_2.r T4_4.l T5_2.r suffix8117 = some suffix8462
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8258)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8189)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8153)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8151)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8118)
            · exact ok_root_2_4_2_b29_b0
            · exact ok_root_2_4_2_b29_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8152)
            · exact ok_root_2_4_2_b29_b2
            · exact ok_root_2_4_2_b29_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8187)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8154)
            · exact ok_root_2_4_2_b29_b4
            · exact ok_root_2_4_2_b29_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8188)
            · exact ok_root_2_4_2_b29_b6
            · exact ok_root_2_4_2_b29_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8222)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8221)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8190)
            · exact ok_root_2_4_2_b29_b8
            · exact ok_root_2_4_2_b29_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8221)
            · exact ok_root_2_4_2_b29_b10
            · exact ok_root_2_4_2_b29_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8256)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8223)
            · exact ok_root_2_4_2_b29_b12
            · exact ok_root_2_4_2_b29_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8257)
            · exact ok_root_2_4_2_b29_b14
            · exact ok_root_2_4_2_b29_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8358)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8294)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8292)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8259)
            · exact ok_root_2_4_2_b29_b16
            · exact ok_root_2_4_2_b29_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8293)
            · exact ok_root_2_4_2_b29_b18
            · exact ok_root_2_4_2_b29_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8328)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8295)
            · exact ok_root_2_4_2_b29_b20
            · exact ok_root_2_4_2_b29_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8329)
            · exact ok_root_2_4_2_b29_b22
            · exact ok_root_2_4_2_b29_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8394)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8392)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8359)
            · exact ok_root_2_4_2_b29_b24
            · exact ok_root_2_4_2_b29_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8393)
            · exact ok_root_2_4_2_b29_b26
            · exact ok_root_2_4_2_b29_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8428)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8395)
            · exact ok_root_2_4_2_b29_b28
            · exact ok_root_2_4_2_b29_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8429)
            · exact ok_root_2_4_2_b29_b30
            · exact ok_root_2_4_2_b29_b31

private theorem ok_root_2_4_2_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_11.r.v).add T3_2.r.v).add T4_4.r.v).add T5_2.l.v) T1_6.r T2_11.r T3_2.r T4_4.r T5_2.l suffix8462 = some suffix8462 := by decide +kernel

private theorem ok_root_2_4_2_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_11.r.v).add T3_2.r.v).add T4_4.r.v).add T5_2.r.v) T1_6.r T2_11.r T3_2.r T4_4.r T5_2.r suffix8462 = some suffix8467 := by decide +kernel

private theorem ok_root_2_4_2 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_6.v).add T2_11.v).add T3_2.v).add T4_4.v).add T5_2.v) T1_6 T2_11 T3_2 T4_4 T5_2 suffix7919 = some suffix8467 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_6 T2_11 T3_2 T4_4 T5_2 suffix7920 = some suffix8467
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7969)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7948)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7929)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7929)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7921)
            · exact ok_root_2_4_2_b0
            · exact ok_root_2_4_2_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7929)
            · exact ok_root_2_4_2_b2
            · exact ok_root_2_4_2_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7947)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7930)
            · exact ok_root_2_4_2_b4
            · exact ok_root_2_4_2_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7947)
            · exact ok_root_2_4_2_b6
            · exact ok_root_2_4_2_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7951)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7951)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7948)
            · exact ok_root_2_4_2_b8
            · exact ok_root_2_4_2_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7951)
            · exact ok_root_2_4_2_b10
            · exact ok_root_2_4_2_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7968)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7952)
            · exact ok_root_2_4_2_b12
            · exact ok_root_2_4_2_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7968)
            · exact ok_root_2_4_2_b14
            · exact ok_root_2_4_2_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8101)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7984)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7983)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7970)
            · exact ok_root_2_4_2_b16
            · exact ok_root_2_4_2_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7983)
            · exact ok_root_2_4_2_b18
            · exact ok_root_2_4_2_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8100)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7985)
            · exact ok_root_2_4_2_b20
            · exact ok_root_2_4_2_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8100)
            · exact ok_root_2_4_2_b22
            · exact ok_root_2_4_2_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8115)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8115)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8102)
            · exact ok_root_2_4_2_b24
            · exact ok_root_2_4_2_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8115)
            · exact ok_root_2_4_2_b26
            · exact ok_root_2_4_2_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8462)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8116)
            · exact ok_root_2_4_2_b28
            · exact ok_root_2_4_2_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8462)
            · exact ok_root_2_4_2_b30
            · exact ok_root_2_4_2_b31

private theorem ok_root_2_4_3_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_11.l.v).add T3_2.l.v).add T4_4.l.v).add T5_3.l.v) T1_6.l T2_11.l T3_2.l T4_4.l T5_3.l suffix8468 = some suffix8488 := by decide +kernel

private theorem ok_root_2_4_3_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_11.l.v).add T3_2.l.v).add T4_4.l.v).add T5_3.r.v) T1_6.l T2_11.l T3_2.l T4_4.l T5_3.r suffix8488 = some suffix8489 := by decide +kernel

private theorem ok_root_2_4_3_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_11.l.v).add T3_2.l.v).add T4_4.r.v).add T5_3.l.v) T1_6.l T2_11.l T3_2.l T4_4.r T5_3.l suffix8489 = some suffix8490 := by decide +kernel

private theorem ok_root_2_4_3_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_11.l.v).add T3_2.l.v).add T4_4.r.v).add T5_3.r.v) T1_6.l T2_11.l T3_2.l T4_4.r T5_3.r suffix8490 = some suffix8490 := by decide +kernel

private theorem ok_root_2_4_3_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_11.l.v).add T3_2.r.v).add T4_4.l.v).add T5_3.l.v) T1_6.l T2_11.l T3_2.r T4_4.l T5_3.l suffix8490 = some suffix8597 := by decide +kernel

private theorem ok_root_2_4_3_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_11.l.v).add T3_2.r.v).add T4_4.l.v).add T5_3.r.v) T1_6.l T2_11.l T3_2.r T4_4.l T5_3.r suffix8597 = some suffix8601 := by decide +kernel

private theorem ok_root_2_4_3_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_11.l.v).add T3_2.r.v).add T4_4.r.v).add T5_3.l.v) T1_6.l T2_11.l T3_2.r T4_4.r T5_3.l suffix8601 = some suffix8604 := by decide +kernel

private theorem ok_root_2_4_3_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_11.l.v).add T3_2.r.v).add T4_4.r.v).add T5_3.r.v) T1_6.l T2_11.l T3_2.r T4_4.r T5_3.r suffix8604 = some suffix8605 := by decide +kernel

private theorem ok_root_2_4_3_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_11.r.v).add T3_2.l.v).add T4_4.l.v).add T5_3.l.v) T1_6.l T2_11.r T3_2.l T4_4.l T5_3.l suffix8605 = some suffix8607 := by decide +kernel

private theorem ok_root_2_4_3_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_11.r.v).add T3_2.l.v).add T4_4.l.v).add T5_3.r.v) T1_6.l T2_11.r T3_2.l T4_4.l T5_3.r suffix8607 = some suffix8607 := by decide +kernel

private theorem ok_root_2_4_3_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_11.r.v).add T3_2.l.v).add T4_4.r.v).add T5_3.l.v) T1_6.l T2_11.r T3_2.l T4_4.r T5_3.l suffix8607 = some suffix8607 := by decide +kernel

private theorem ok_root_2_4_3_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_11.r.v).add T3_2.l.v).add T4_4.r.v).add T5_3.r.v) T1_6.l T2_11.r T3_2.l T4_4.r T5_3.r suffix8607 = some suffix8607 := by decide +kernel

private theorem ok_root_2_4_3_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_11.r.v).add T3_2.r.v).add T4_4.l.v).add T5_3.l.v) T1_6.l T2_11.r T3_2.r T4_4.l T5_3.l suffix8607 = some suffix8729 := by decide +kernel

private theorem ok_root_2_4_3_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_11.r.v).add T3_2.r.v).add T4_4.l.v).add T5_3.r.v) T1_6.l T2_11.r T3_2.r T4_4.l T5_3.r suffix8729 = some suffix8735 := by decide +kernel

private theorem ok_root_2_4_3_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_11.r.v).add T3_2.r.v).add T4_4.r.v).add T5_3.l.v) T1_6.l T2_11.r T3_2.r T4_4.r T5_3.l suffix8735 = some suffix8740 := by decide +kernel

private theorem ok_root_2_4_3_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_11.r.v).add T3_2.r.v).add T4_4.r.v).add T5_3.r.v) T1_6.l T2_11.r T3_2.r T4_4.r T5_3.r suffix8740 = some suffix8741 := by decide +kernel

private theorem ok_root_2_4_3_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_11.l.v).add T3_2.l.v).add T4_4.l.v).add T5_3.l.v) T1_6.r T2_11.l T3_2.l T4_4.l T5_3.l suffix8741 = some suffix8813 := by decide +kernel

private theorem ok_root_2_4_3_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_11.l.v).add T3_2.l.v).add T4_4.l.v).add T5_3.r.v) T1_6.r T2_11.l T3_2.l T4_4.l T5_3.r suffix8813 = some suffix8816 := by decide +kernel

private theorem ok_root_2_4_3_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_11.l.v).add T3_2.l.v).add T4_4.r.v).add T5_3.l.v) T1_6.r T2_11.l T3_2.l T4_4.r T5_3.l suffix8816 = some suffix8817 := by decide +kernel

private theorem ok_root_2_4_3_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_11.l.v).add T3_2.l.v).add T4_4.r.v).add T5_3.r.v) T1_6.r T2_11.l T3_2.l T4_4.r T5_3.r suffix8817 = some suffix8817 := by decide +kernel

private theorem ok_root_2_4_3_b20_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.l.l.v).add T3_2.r.l.v).add T4_4.l.l.v).add T5_3.l.l.v) T1_6.r.l T2_11.l.l T3_2.r.l T4_4.l.l T5_3.l.l suffix8818 = some suffix8819 := by decide +kernel

private theorem ok_root_2_4_3_b20_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.l.l.v).add T3_2.r.l.v).add T4_4.l.l.v).add T5_3.l.r.v) T1_6.r.l T2_11.l.l T3_2.r.l T4_4.l.l T5_3.l.r suffix8819 = some suffix8820 := by decide +kernel

private theorem ok_root_2_4_3_b20_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.l.l.v).add T3_2.r.l.v).add T4_4.l.r.v).add T5_3.l.l.v) T1_6.r.l T2_11.l.l T3_2.r.l T4_4.l.r T5_3.l.l suffix8820 = some suffix8821 := by decide +kernel

private theorem ok_root_2_4_3_b20_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.l.l.v).add T3_2.r.l.v).add T4_4.l.r.v).add T5_3.l.r.v) T1_6.r.l T2_11.l.l T3_2.r.l T4_4.l.r T5_3.l.r suffix8821 = some suffix8822 := by decide +kernel

private theorem ok_root_2_4_3_b20_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.l.l.v).add T3_2.r.r.v).add T4_4.l.l.v).add T5_3.l.l.v) T1_6.r.l T2_11.l.l T3_2.r.r T4_4.l.l T5_3.l.l suffix8822 = some suffix8823 := by decide +kernel

private theorem ok_root_2_4_3_b20_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.l.l.v).add T3_2.r.r.v).add T4_4.l.l.v).add T5_3.l.r.v) T1_6.r.l T2_11.l.l T3_2.r.r T4_4.l.l T5_3.l.r suffix8823 = some suffix8824 := by decide +kernel

private theorem ok_root_2_4_3_b20_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.l.l.v).add T3_2.r.r.v).add T4_4.l.r.v).add T5_3.l.l.v) T1_6.r.l T2_11.l.l T3_2.r.r T4_4.l.r T5_3.l.l suffix8824 = some suffix8825 := by decide +kernel

private theorem ok_root_2_4_3_b20_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.l.l.v).add T3_2.r.r.v).add T4_4.l.r.v).add T5_3.l.r.v) T1_6.r.l T2_11.l.l T3_2.r.r T4_4.l.r T5_3.l.r suffix8825 = some suffix8826 := by decide +kernel

private theorem ok_root_2_4_3_b20_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.l.r.v).add T3_2.r.l.v).add T4_4.l.l.v).add T5_3.l.l.v) T1_6.r.l T2_11.l.r T3_2.r.l T4_4.l.l T5_3.l.l suffix8826 = some suffix8859 := by decide +kernel

private theorem ok_root_2_4_3_b20_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.l.r.v).add T3_2.r.l.v).add T4_4.l.l.v).add T5_3.l.r.v) T1_6.r.l T2_11.l.r T3_2.r.l T4_4.l.l T5_3.l.r suffix8859 = some suffix8888 := by decide +kernel

private theorem ok_root_2_4_3_b20_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.l.r.v).add T3_2.r.l.v).add T4_4.l.r.v).add T5_3.l.l.v) T1_6.r.l T2_11.l.r T3_2.r.l T4_4.l.r T5_3.l.l suffix8888 = some suffix8905 := by decide +kernel

private theorem ok_root_2_4_3_b20_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.l.r.v).add T3_2.r.l.v).add T4_4.l.r.v).add T5_3.l.r.v) T1_6.r.l T2_11.l.r T3_2.r.l T4_4.l.r T5_3.l.r suffix8905 = some suffix8915 := by decide +kernel

private theorem ok_root_2_4_3_b20_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.l.r.v).add T3_2.r.r.v).add T4_4.l.l.v).add T5_3.l.l.v) T1_6.r.l T2_11.l.r T3_2.r.r T4_4.l.l T5_3.l.l suffix8915 = some suffix8948 := by decide +kernel

private theorem ok_root_2_4_3_b20_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.l.r.v).add T3_2.r.r.v).add T4_4.l.l.v).add T5_3.l.r.v) T1_6.r.l T2_11.l.r T3_2.r.r T4_4.l.l T5_3.l.r suffix8948 = some suffix8975 := by decide +kernel

private theorem ok_root_2_4_3_b20_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.l.r.v).add T3_2.r.r.v).add T4_4.l.r.v).add T5_3.l.l.v) T1_6.r.l T2_11.l.r T3_2.r.r T4_4.l.r T5_3.l.l suffix8975 = some suffix9000 := by decide +kernel

private theorem ok_root_2_4_3_b20_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.l.r.v).add T3_2.r.r.v).add T4_4.l.r.v).add T5_3.l.r.v) T1_6.r.l T2_11.l.r T3_2.r.r T4_4.l.r T5_3.l.r suffix9000 = some suffix9019 := by decide +kernel

private theorem ok_root_2_4_3_b20_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.l.l.v).add T3_2.r.l.v).add T4_4.l.l.v).add T5_3.l.l.v) T1_6.r.r T2_11.l.l T3_2.r.l T4_4.l.l T5_3.l.l suffix9019 = some suffix9020 := by decide +kernel

private theorem ok_root_2_4_3_b20_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.l.l.v).add T3_2.r.l.v).add T4_4.l.l.v).add T5_3.l.r.v) T1_6.r.r T2_11.l.l T3_2.r.l T4_4.l.l T5_3.l.r suffix9020 = some suffix9021 := by decide +kernel

private theorem ok_root_2_4_3_b20_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.l.l.v).add T3_2.r.l.v).add T4_4.l.r.v).add T5_3.l.l.v) T1_6.r.r T2_11.l.l T3_2.r.l T4_4.l.r T5_3.l.l suffix9021 = some suffix9022 := by decide +kernel

private theorem ok_root_2_4_3_b20_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.l.l.v).add T3_2.r.l.v).add T4_4.l.r.v).add T5_3.l.r.v) T1_6.r.r T2_11.l.l T3_2.r.l T4_4.l.r T5_3.l.r suffix9022 = some suffix9022 := by decide +kernel

private theorem ok_root_2_4_3_b20_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.l.l.v).add T3_2.r.r.v).add T4_4.l.l.v).add T5_3.l.l.v) T1_6.r.r T2_11.l.l T3_2.r.r T4_4.l.l T5_3.l.l suffix9022 = some suffix9023 := by decide +kernel

private theorem ok_root_2_4_3_b20_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.l.l.v).add T3_2.r.r.v).add T4_4.l.l.v).add T5_3.l.r.v) T1_6.r.r T2_11.l.l T3_2.r.r T4_4.l.l T5_3.l.r suffix9023 = some suffix9024 := by decide +kernel

private theorem ok_root_2_4_3_b20_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.l.l.v).add T3_2.r.r.v).add T4_4.l.r.v).add T5_3.l.l.v) T1_6.r.r T2_11.l.l T3_2.r.r T4_4.l.r T5_3.l.l suffix9024 = some suffix9025 := by decide +kernel

private theorem ok_root_2_4_3_b20_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.l.l.v).add T3_2.r.r.v).add T4_4.l.r.v).add T5_3.l.r.v) T1_6.r.r T2_11.l.l T3_2.r.r T4_4.l.r T5_3.l.r suffix9025 = some suffix9025 := by decide +kernel

private theorem ok_root_2_4_3_b20_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.l.r.v).add T3_2.r.l.v).add T4_4.l.l.v).add T5_3.l.l.v) T1_6.r.r T2_11.l.r T3_2.r.l T4_4.l.l T5_3.l.l suffix9025 = some suffix9058 := by decide +kernel

private theorem ok_root_2_4_3_b20_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.l.r.v).add T3_2.r.l.v).add T4_4.l.l.v).add T5_3.l.r.v) T1_6.r.r T2_11.l.r T3_2.r.l T4_4.l.l T5_3.l.r suffix9058 = some suffix9082 := by decide +kernel

private theorem ok_root_2_4_3_b20_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.l.r.v).add T3_2.r.l.v).add T4_4.l.r.v).add T5_3.l.l.v) T1_6.r.r T2_11.l.r T3_2.r.l T4_4.l.r T5_3.l.l suffix9082 = some suffix9083 := by decide +kernel

private theorem ok_root_2_4_3_b20_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.l.r.v).add T3_2.r.l.v).add T4_4.l.r.v).add T5_3.l.r.v) T1_6.r.r T2_11.l.r T3_2.r.l T4_4.l.r T5_3.l.r suffix9083 = some suffix9088 := by decide +kernel

private theorem ok_root_2_4_3_b20_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.l.r.v).add T3_2.r.r.v).add T4_4.l.l.v).add T5_3.l.l.v) T1_6.r.r T2_11.l.r T3_2.r.r T4_4.l.l T5_3.l.l suffix9088 = some suffix9121 := by decide +kernel

private theorem ok_root_2_4_3_b20_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.l.r.v).add T3_2.r.r.v).add T4_4.l.l.v).add T5_3.l.r.v) T1_6.r.r T2_11.l.r T3_2.r.r T4_4.l.l T5_3.l.r suffix9121 = some suffix9144 := by decide +kernel

private theorem ok_root_2_4_3_b20_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.l.r.v).add T3_2.r.r.v).add T4_4.l.r.v).add T5_3.l.l.v) T1_6.r.r T2_11.l.r T3_2.r.r T4_4.l.r T5_3.l.l suffix9144 = some suffix9145 := by decide +kernel

private theorem ok_root_2_4_3_b20_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.l.r.v).add T3_2.r.r.v).add T4_4.l.r.v).add T5_3.l.r.v) T1_6.r.r T2_11.l.r T3_2.r.r T4_4.l.r T5_3.l.r suffix9145 = some suffix9159 := by decide +kernel

private theorem ok_root_2_4_3_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_11.l.v).add T3_2.r.v).add T4_4.l.v).add T5_3.l.v) T1_6.r T2_11.l T3_2.r T4_4.l T5_3.l suffix8817 = some suffix9159 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_6.r T2_11.l T3_2.r T4_4.l T5_3.l suffix8818 = some suffix9159
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9019)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8826)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8822)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8820)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8819)
            · exact ok_root_2_4_3_b20_b0
            · exact ok_root_2_4_3_b20_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8821)
            · exact ok_root_2_4_3_b20_b2
            · exact ok_root_2_4_3_b20_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8824)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8823)
            · exact ok_root_2_4_3_b20_b4
            · exact ok_root_2_4_3_b20_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8825)
            · exact ok_root_2_4_3_b20_b6
            · exact ok_root_2_4_3_b20_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8915)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8888)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8859)
            · exact ok_root_2_4_3_b20_b8
            · exact ok_root_2_4_3_b20_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8905)
            · exact ok_root_2_4_3_b20_b10
            · exact ok_root_2_4_3_b20_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8975)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8948)
            · exact ok_root_2_4_3_b20_b12
            · exact ok_root_2_4_3_b20_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9000)
            · exact ok_root_2_4_3_b20_b14
            · exact ok_root_2_4_3_b20_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9025)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9022)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9021)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9020)
            · exact ok_root_2_4_3_b20_b16
            · exact ok_root_2_4_3_b20_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9022)
            · exact ok_root_2_4_3_b20_b18
            · exact ok_root_2_4_3_b20_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9024)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9023)
            · exact ok_root_2_4_3_b20_b20
            · exact ok_root_2_4_3_b20_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9025)
            · exact ok_root_2_4_3_b20_b22
            · exact ok_root_2_4_3_b20_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9088)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9082)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9058)
            · exact ok_root_2_4_3_b20_b24
            · exact ok_root_2_4_3_b20_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9083)
            · exact ok_root_2_4_3_b20_b26
            · exact ok_root_2_4_3_b20_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9144)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9121)
            · exact ok_root_2_4_3_b20_b28
            · exact ok_root_2_4_3_b20_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9145)
            · exact ok_root_2_4_3_b20_b30
            · exact ok_root_2_4_3_b20_b31

private theorem ok_root_2_4_3_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_11.l.v).add T3_2.r.v).add T4_4.l.v).add T5_3.r.v) T1_6.r T2_11.l T3_2.r T4_4.l T5_3.r suffix9159 = some suffix9168 := by decide +kernel

private theorem ok_root_2_4_3_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_11.l.v).add T3_2.r.v).add T4_4.r.v).add T5_3.l.v) T1_6.r T2_11.l T3_2.r T4_4.r T5_3.l suffix9168 = some suffix9177 := by decide +kernel

private theorem ok_root_2_4_3_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_11.l.v).add T3_2.r.v).add T4_4.r.v).add T5_3.r.v) T1_6.r T2_11.l T3_2.r T4_4.r T5_3.r suffix9177 = some suffix9180 := by decide +kernel

private theorem ok_root_2_4_3_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_11.r.v).add T3_2.l.v).add T4_4.l.v).add T5_3.l.v) T1_6.r T2_11.r T3_2.l T4_4.l T5_3.l suffix9180 = some suffix9259 := by decide +kernel

private theorem ok_root_2_4_3_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_11.r.v).add T3_2.l.v).add T4_4.l.v).add T5_3.r.v) T1_6.r T2_11.r T3_2.l T4_4.l T5_3.r suffix9259 = some suffix9263 := by decide +kernel

private theorem ok_root_2_4_3_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_11.r.v).add T3_2.l.v).add T4_4.r.v).add T5_3.l.v) T1_6.r T2_11.r T3_2.l T4_4.r T5_3.l suffix9263 = some suffix9264 := by decide +kernel

private theorem ok_root_2_4_3_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_11.r.v).add T3_2.l.v).add T4_4.r.v).add T5_3.r.v) T1_6.r T2_11.r T3_2.l T4_4.r T5_3.r suffix9264 = some suffix9264 := by decide +kernel

private theorem ok_root_2_4_3_b28_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.r.l.v).add T3_2.r.l.v).add T4_4.l.l.v).add T5_3.l.l.v) T1_6.r.l T2_11.r.l T3_2.r.l T4_4.l.l T5_3.l.l suffix9265 = some suffix9298 := by decide +kernel

private theorem ok_root_2_4_3_b28_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.r.l.v).add T3_2.r.l.v).add T4_4.l.l.v).add T5_3.l.r.v) T1_6.r.l T2_11.r.l T3_2.r.l T4_4.l.l T5_3.l.r suffix9298 = some suffix9329 := by decide +kernel

private theorem ok_root_2_4_3_b28_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.r.l.v).add T3_2.r.l.v).add T4_4.l.r.v).add T5_3.l.l.v) T1_6.r.l T2_11.r.l T3_2.r.l T4_4.l.r T5_3.l.l suffix9329 = some suffix9354 := by decide +kernel

private theorem ok_root_2_4_3_b28_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.r.l.v).add T3_2.r.l.v).add T4_4.l.r.v).add T5_3.l.r.v) T1_6.r.l T2_11.r.l T3_2.r.l T4_4.l.r T5_3.l.r suffix9354 = some suffix9371 := by decide +kernel

private theorem ok_root_2_4_3_b28_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.r.l.v).add T3_2.r.r.v).add T4_4.l.l.v).add T5_3.l.l.v) T1_6.r.l T2_11.r.l T3_2.r.r T4_4.l.l T5_3.l.l suffix9371 = some suffix9404 := by decide +kernel

private theorem ok_root_2_4_3_b28_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.r.l.v).add T3_2.r.r.v).add T4_4.l.l.v).add T5_3.l.r.v) T1_6.r.l T2_11.r.l T3_2.r.r T4_4.l.l T5_3.l.r suffix9404 = some suffix9437 := by decide +kernel

private theorem ok_root_2_4_3_b28_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.r.l.v).add T3_2.r.r.v).add T4_4.l.r.v).add T5_3.l.l.v) T1_6.r.l T2_11.r.l T3_2.r.r T4_4.l.r T5_3.l.l suffix9437 = some suffix9470 := by decide +kernel

private theorem ok_root_2_4_3_b28_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.r.l.v).add T3_2.r.r.v).add T4_4.l.r.v).add T5_3.l.r.v) T1_6.r.l T2_11.r.l T3_2.r.r T4_4.l.r T5_3.l.r suffix9470 = some suffix9503 := by decide +kernel

private theorem ok_root_2_4_3_b28_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.r.r.v).add T3_2.r.l.v).add T4_4.l.l.v).add T5_3.l.l.v) T1_6.r.l T2_11.r.r T3_2.r.l T4_4.l.l T5_3.l.l suffix9503 = some suffix9532 := by decide +kernel

private theorem ok_root_2_4_3_b28_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.r.r.v).add T3_2.r.l.v).add T4_4.l.l.v).add T5_3.l.r.v) T1_6.r.l T2_11.r.r T3_2.r.l T4_4.l.l T5_3.l.r suffix9532 = some suffix9543 := by decide +kernel

private theorem ok_root_2_4_3_b28_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.r.r.v).add T3_2.r.l.v).add T4_4.l.r.v).add T5_3.l.l.v) T1_6.r.l T2_11.r.r T3_2.r.l T4_4.l.r T5_3.l.l suffix9543 = some suffix9544 := by decide +kernel

private theorem ok_root_2_4_3_b28_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.r.r.v).add T3_2.r.l.v).add T4_4.l.r.v).add T5_3.l.r.v) T1_6.r.l T2_11.r.r T3_2.r.l T4_4.l.r T5_3.l.r suffix9544 = some suffix9549 := by decide +kernel

private theorem ok_root_2_4_3_b28_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.r.r.v).add T3_2.r.r.v).add T4_4.l.l.v).add T5_3.l.l.v) T1_6.r.l T2_11.r.r T3_2.r.r T4_4.l.l T5_3.l.l suffix9549 = some suffix9582 := by decide +kernel

private theorem ok_root_2_4_3_b28_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.r.r.v).add T3_2.r.r.v).add T4_4.l.l.v).add T5_3.l.r.v) T1_6.r.l T2_11.r.r T3_2.r.r T4_4.l.l T5_3.l.r suffix9582 = some suffix9613 := by decide +kernel

private theorem ok_root_2_4_3_b28_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.r.r.v).add T3_2.r.r.v).add T4_4.l.r.v).add T5_3.l.l.v) T1_6.r.l T2_11.r.r T3_2.r.r T4_4.l.r T5_3.l.l suffix9613 = some suffix9646 := by decide +kernel

private theorem ok_root_2_4_3_b28_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.r.r.v).add T3_2.r.r.v).add T4_4.l.r.v).add T5_3.l.r.v) T1_6.r.l T2_11.r.r T3_2.r.r T4_4.l.r T5_3.l.r suffix9646 = some suffix9675 := by decide +kernel

private theorem ok_root_2_4_3_b28_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.r.l.v).add T3_2.r.l.v).add T4_4.l.l.v).add T5_3.l.l.v) T1_6.r.r T2_11.r.l T3_2.r.l T4_4.l.l T5_3.l.l suffix9675 = some suffix9708 := by decide +kernel

private theorem ok_root_2_4_3_b28_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.r.l.v).add T3_2.r.l.v).add T4_4.l.l.v).add T5_3.l.r.v) T1_6.r.r T2_11.r.l T3_2.r.l T4_4.l.l T5_3.l.r suffix9708 = some suffix9741 := by decide +kernel

private theorem ok_root_2_4_3_b28_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.r.l.v).add T3_2.r.l.v).add T4_4.l.r.v).add T5_3.l.l.v) T1_6.r.r T2_11.r.l T3_2.r.l T4_4.l.r T5_3.l.l suffix9741 = some suffix9766 := by decide +kernel

private theorem ok_root_2_4_3_b28_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.r.l.v).add T3_2.r.l.v).add T4_4.l.r.v).add T5_3.l.r.v) T1_6.r.r T2_11.r.l T3_2.r.l T4_4.l.r T5_3.l.r suffix9766 = some suffix9789 := by decide +kernel

private theorem ok_root_2_4_3_b28_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.r.l.v).add T3_2.r.r.v).add T4_4.l.l.v).add T5_3.l.l.v) T1_6.r.r T2_11.r.l T3_2.r.r T4_4.l.l T5_3.l.l suffix9789 = some suffix9822 := by decide +kernel

private theorem ok_root_2_4_3_b28_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.r.l.v).add T3_2.r.r.v).add T4_4.l.l.v).add T5_3.l.r.v) T1_6.r.r T2_11.r.l T3_2.r.r T4_4.l.l T5_3.l.r suffix9822 = some suffix9855 := by decide +kernel

private theorem ok_root_2_4_3_b28_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.r.l.v).add T3_2.r.r.v).add T4_4.l.r.v).add T5_3.l.l.v) T1_6.r.r T2_11.r.l T3_2.r.r T4_4.l.r T5_3.l.l suffix9855 = some suffix9888 := by decide +kernel

private theorem ok_root_2_4_3_b28_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.r.l.v).add T3_2.r.r.v).add T4_4.l.r.v).add T5_3.l.r.v) T1_6.r.r T2_11.r.l T3_2.r.r T4_4.l.r T5_3.l.r suffix9888 = some suffix9921 := by decide +kernel

private theorem ok_root_2_4_3_b28_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.r.r.v).add T3_2.r.l.v).add T4_4.l.l.v).add T5_3.l.l.v) T1_6.r.r T2_11.r.r T3_2.r.l T4_4.l.l T5_3.l.l suffix9921 = some suffix9954 := by decide +kernel

private theorem ok_root_2_4_3_b28_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.r.r.v).add T3_2.r.l.v).add T4_4.l.l.v).add T5_3.l.r.v) T1_6.r.r T2_11.r.r T3_2.r.l T4_4.l.l T5_3.l.r suffix9954 = some suffix9985 := by decide +kernel

private theorem ok_root_2_4_3_b28_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.r.r.v).add T3_2.r.l.v).add T4_4.l.r.v).add T5_3.l.l.v) T1_6.r.r T2_11.r.r T3_2.r.l T4_4.l.r T5_3.l.l suffix9985 = some suffix10010 := by decide +kernel

private theorem ok_root_2_4_3_b28_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.r.r.v).add T3_2.r.l.v).add T4_4.l.r.v).add T5_3.l.r.v) T1_6.r.r T2_11.r.r T3_2.r.l T4_4.l.r T5_3.l.r suffix10010 = some suffix10031 := by decide +kernel

private theorem ok_root_2_4_3_b28_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.r.r.v).add T3_2.r.r.v).add T4_4.l.l.v).add T5_3.l.l.v) T1_6.r.r T2_11.r.r T3_2.r.r T4_4.l.l T5_3.l.l suffix10031 = some suffix10064 := by decide +kernel

private theorem ok_root_2_4_3_b28_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.r.r.v).add T3_2.r.r.v).add T4_4.l.l.v).add T5_3.l.r.v) T1_6.r.r T2_11.r.r T3_2.r.r T4_4.l.l T5_3.l.r suffix10064 = some suffix10097 := by decide +kernel

private theorem ok_root_2_4_3_b28_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.r.r.v).add T3_2.r.r.v).add T4_4.l.r.v).add T5_3.l.l.v) T1_6.r.r T2_11.r.r T3_2.r.r T4_4.l.r T5_3.l.l suffix10097 = some suffix10130 := by decide +kernel

private theorem ok_root_2_4_3_b28_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.r.r.v).add T3_2.r.r.v).add T4_4.l.r.v).add T5_3.l.r.v) T1_6.r.r T2_11.r.r T3_2.r.r T4_4.l.r T5_3.l.r suffix10130 = some suffix10163 := by decide +kernel

private theorem ok_root_2_4_3_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_11.r.v).add T3_2.r.v).add T4_4.l.v).add T5_3.l.v) T1_6.r T2_11.r T3_2.r T4_4.l T5_3.l suffix9264 = some suffix10163 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_6.r T2_11.r T3_2.r T4_4.l T5_3.l suffix9265 = some suffix10163
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9675)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9503)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9371)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9329)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9298)
            · exact ok_root_2_4_3_b28_b0
            · exact ok_root_2_4_3_b28_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9354)
            · exact ok_root_2_4_3_b28_b2
            · exact ok_root_2_4_3_b28_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9437)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9404)
            · exact ok_root_2_4_3_b28_b4
            · exact ok_root_2_4_3_b28_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9470)
            · exact ok_root_2_4_3_b28_b6
            · exact ok_root_2_4_3_b28_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9549)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9543)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9532)
            · exact ok_root_2_4_3_b28_b8
            · exact ok_root_2_4_3_b28_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9544)
            · exact ok_root_2_4_3_b28_b10
            · exact ok_root_2_4_3_b28_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9613)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9582)
            · exact ok_root_2_4_3_b28_b12
            · exact ok_root_2_4_3_b28_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9646)
            · exact ok_root_2_4_3_b28_b14
            · exact ok_root_2_4_3_b28_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9921)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9789)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9741)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9708)
            · exact ok_root_2_4_3_b28_b16
            · exact ok_root_2_4_3_b28_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9766)
            · exact ok_root_2_4_3_b28_b18
            · exact ok_root_2_4_3_b28_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9855)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9822)
            · exact ok_root_2_4_3_b28_b20
            · exact ok_root_2_4_3_b28_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9888)
            · exact ok_root_2_4_3_b28_b22
            · exact ok_root_2_4_3_b28_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10031)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9985)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9954)
            · exact ok_root_2_4_3_b28_b24
            · exact ok_root_2_4_3_b28_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10010)
            · exact ok_root_2_4_3_b28_b26
            · exact ok_root_2_4_3_b28_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10097)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10064)
            · exact ok_root_2_4_3_b28_b28
            · exact ok_root_2_4_3_b28_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10130)
            · exact ok_root_2_4_3_b28_b30
            · exact ok_root_2_4_3_b28_b31

private theorem ok_root_2_4_3_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_11.r.v).add T3_2.r.v).add T4_4.l.v).add T5_3.r.v) T1_6.r T2_11.r T3_2.r T4_4.l T5_3.r suffix10163 = some suffix10322 := by decide +kernel

private theorem ok_root_2_4_3_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_11.r.v).add T3_2.r.v).add T4_4.r.v).add T5_3.l.v) T1_6.r T2_11.r T3_2.r T4_4.r T5_3.l suffix10322 = some suffix10429 := by decide +kernel

private theorem ok_root_2_4_3_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_11.r.v).add T3_2.r.v).add T4_4.r.v).add T5_3.r.v) T1_6.r T2_11.r T3_2.r T4_4.r T5_3.r suffix10429 = some suffix10435 := by decide +kernel

private theorem ok_root_2_4_3 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_6.v).add T2_11.v).add T3_2.v).add T4_4.v).add T5_3.v) T1_6 T2_11 T3_2 T4_4 T5_3 suffix8467 = some suffix10435 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_6 T2_11 T3_2 T4_4 T5_3 suffix8468 = some suffix10435
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8741)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8605)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8490)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8489)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8488)
            · exact ok_root_2_4_3_b0
            · exact ok_root_2_4_3_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8490)
            · exact ok_root_2_4_3_b2
            · exact ok_root_2_4_3_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8601)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8597)
            · exact ok_root_2_4_3_b4
            · exact ok_root_2_4_3_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8604)
            · exact ok_root_2_4_3_b6
            · exact ok_root_2_4_3_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8607)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8607)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8607)
            · exact ok_root_2_4_3_b8
            · exact ok_root_2_4_3_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8607)
            · exact ok_root_2_4_3_b10
            · exact ok_root_2_4_3_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8735)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8729)
            · exact ok_root_2_4_3_b12
            · exact ok_root_2_4_3_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8740)
            · exact ok_root_2_4_3_b14
            · exact ok_root_2_4_3_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9180)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8817)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8816)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8813)
            · exact ok_root_2_4_3_b16
            · exact ok_root_2_4_3_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8817)
            · exact ok_root_2_4_3_b18
            · exact ok_root_2_4_3_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9168)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9159)
            · exact ok_root_2_4_3_b20
            · exact ok_root_2_4_3_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9177)
            · exact ok_root_2_4_3_b22
            · exact ok_root_2_4_3_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9264)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9263)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9259)
            · exact ok_root_2_4_3_b24
            · exact ok_root_2_4_3_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9264)
            · exact ok_root_2_4_3_b26
            · exact ok_root_2_4_3_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10322)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10163)
            · exact ok_root_2_4_3_b28
            · exact ok_root_2_4_3_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10429)
            · exact ok_root_2_4_3_b30
            · exact ok_root_2_4_3_b31

private theorem ok_root_2_4_4 : run_root_2_4 T5_4 suffix10435 = some suffix10438 := by decide +kernel

private theorem ok_root_2_4_5 : run_root_2_4 T5_5 suffix10438 = some suffix10438 := by decide +kernel

private theorem ok_root_2_4_6 : run_root_2_4 T5_6 suffix10438 = some suffix10438 := by decide +kernel

private theorem ok_root_2_4_7 : run_root_2_4 T5_7 suffix10438 = some suffix10438 := by decide +kernel

private theorem ok_root_2_4_8 : run_root_2_4 T5_8 suffix10438 = some suffix10438 := by decide +kernel

private theorem ok_root_2_4_9 : run_root_2_4 T5_9 suffix10438 = some suffix10438 := by decide +kernel

private theorem ok_root_2_4_10 : run_root_2_4 T5_10 suffix10438 = some suffix10438 := by decide +kernel

private theorem ok_root_2_4_11 : run_root_2_4 T5_11 suffix10438 = some suffix10438 := by decide +kernel

private theorem ok_root_2_4 : run_root_2 T4_4 suffix7918 = some suffix10438 := by
  have h12 : allH [] run_root_2_4 suffix10438 = some suffix10438 := rfl
  have h11 := prepend (f := run_root_2_4) ok_root_2_4_11 h12
  have h10 := prepend (f := run_root_2_4) ok_root_2_4_10 h11
  have h9 := prepend (f := run_root_2_4) ok_root_2_4_9 h10
  have h8 := prepend (f := run_root_2_4) ok_root_2_4_8 h9
  have h7 := prepend (f := run_root_2_4) ok_root_2_4_7 h8
  have h6 := prepend (f := run_root_2_4) ok_root_2_4_6 h7
  have h5 := prepend (f := run_root_2_4) ok_root_2_4_5 h6
  have h4 := prepend (f := run_root_2_4) ok_root_2_4_4 h5
  have h3 := prepend (f := run_root_2_4) ok_root_2_4_3 h4
  have h2 := prepend (f := run_root_2_4) ok_root_2_4_2 h3
  have h1 := prepend (f := run_root_2_4) ok_root_2_4_1 h2
  have h0 := prepend (f := run_root_2_4) ok_root_2_4_0 h1
  exact h0

private theorem ok_root_2_5 : run_root_2 T4_5 suffix10438 = some suffix10442 := by decide +kernel

private theorem ok_root_2_6 : run_root_2 T4_6 suffix10442 = some suffix10442 := by decide +kernel

private theorem ok_root_2_7 : run_root_2 T4_7 suffix10442 = some suffix10442 := by decide +kernel

private theorem ok_root_2_8 : run_root_2 T4_8 suffix10442 = some suffix10442 := by decide +kernel

private theorem ok_root_2_9 : run_root_2 T4_9 suffix10442 = some suffix10442 := by decide +kernel

private theorem ok_root_2_10 : run_root_2 T4_10 suffix10442 = some suffix10442 := by decide +kernel

private theorem ok_root_2_11 : run_root_2 T4_11 suffix10442 = some suffix10442 := by decide +kernel

private theorem ok_root_2 : run_root T3_2 suffix246 = some suffix10442 := by
  have h12 : allH [] run_root_2 suffix10442 = some suffix10442 := rfl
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
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_6.v).add T2_11.v).add T3_3.v).add v.v) T1_6 T2_11 T3_3 v L5

private theorem ok_root_3_0 : run_root_3 T4_0 suffix10442 = some suffix10442 := by decide +kernel

private theorem ok_root_3_1 : run_root_3 T4_1 suffix10442 = some suffix10442 := by decide +kernel

private theorem ok_root_3_2 : run_root_3 T4_2 suffix10442 = some suffix10445 := by decide +kernel

private noncomputable def run_root_3_3 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_6.v).add T2_11.v).add T3_3.v).add T4_3.v).add v.v) T1_6 T2_11 T3_3 T4_3 v

private theorem ok_root_3_3_0 : run_root_3_3 T5_0 suffix10445 = some suffix10445 := by decide +kernel

private theorem ok_root_3_3_1 : run_root_3_3 T5_1 suffix10445 = some suffix10448 := by decide +kernel

private theorem ok_root_3_3_2_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_11.l.v).add T3_3.l.v).add T4_3.l.v).add T5_2.l.v) T1_6.l T2_11.l T3_3.l T4_3.l T5_2.l suffix10449 = some suffix10450 := by decide +kernel

private theorem ok_root_3_3_2_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_11.l.v).add T3_3.l.v).add T4_3.l.v).add T5_2.r.v) T1_6.l T2_11.l T3_3.l T4_3.l T5_2.r suffix10450 = some suffix10451 := by decide +kernel

private theorem ok_root_3_3_2_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_11.l.v).add T3_3.l.v).add T4_3.r.v).add T5_2.l.v) T1_6.l T2_11.l T3_3.l T4_3.r T5_2.l suffix10451 = some suffix10452 := by decide +kernel

private theorem ok_root_3_3_2_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_11.l.v).add T3_3.l.v).add T4_3.r.v).add T5_2.r.v) T1_6.l T2_11.l T3_3.l T4_3.r T5_2.r suffix10452 = some suffix10453 := by decide +kernel

private theorem ok_root_3_3_2_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_11.l.v).add T3_3.r.v).add T4_3.l.v).add T5_2.l.v) T1_6.l T2_11.l T3_3.r T4_3.l T5_2.l suffix10453 = some suffix10453 := by decide +kernel

private theorem ok_root_3_3_2_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_11.l.v).add T3_3.r.v).add T4_3.l.v).add T5_2.r.v) T1_6.l T2_11.l T3_3.r T4_3.l T5_2.r suffix10453 = some suffix10453 := by decide +kernel

private theorem ok_root_3_3_2_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_11.l.v).add T3_3.r.v).add T4_3.r.v).add T5_2.l.v) T1_6.l T2_11.l T3_3.r T4_3.r T5_2.l suffix10453 = some suffix10453 := by decide +kernel

private theorem ok_root_3_3_2_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_11.l.v).add T3_3.r.v).add T4_3.r.v).add T5_2.r.v) T1_6.l T2_11.l T3_3.r T4_3.r T5_2.r suffix10453 = some suffix10453 := by decide +kernel

private theorem ok_root_3_3_2_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_11.r.v).add T3_3.l.v).add T4_3.l.v).add T5_2.l.v) T1_6.l T2_11.r T3_3.l T4_3.l T5_2.l suffix10453 = some suffix10454 := by decide +kernel

private theorem ok_root_3_3_2_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_11.r.v).add T3_3.l.v).add T4_3.l.v).add T5_2.r.v) T1_6.l T2_11.r T3_3.l T4_3.l T5_2.r suffix10454 = some suffix10455 := by decide +kernel

private theorem ok_root_3_3_2_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_11.r.v).add T3_3.l.v).add T4_3.r.v).add T5_2.l.v) T1_6.l T2_11.r T3_3.l T4_3.r T5_2.l suffix10455 = some suffix10456 := by decide +kernel

private theorem ok_root_3_3_2_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_11.r.v).add T3_3.l.v).add T4_3.r.v).add T5_2.r.v) T1_6.l T2_11.r T3_3.l T4_3.r T5_2.r suffix10456 = some suffix10470 := by decide +kernel

private theorem ok_root_3_3_2_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_11.r.v).add T3_3.r.v).add T4_3.l.v).add T5_2.l.v) T1_6.l T2_11.r T3_3.r T4_3.l T5_2.l suffix10470 = some suffix10470 := by decide +kernel

private theorem ok_root_3_3_2_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_11.r.v).add T3_3.r.v).add T4_3.l.v).add T5_2.r.v) T1_6.l T2_11.r T3_3.r T4_3.l T5_2.r suffix10470 = some suffix10470 := by decide +kernel

private theorem ok_root_3_3_2_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_11.r.v).add T3_3.r.v).add T4_3.r.v).add T5_2.l.v) T1_6.l T2_11.r T3_3.r T4_3.r T5_2.l suffix10470 = some suffix10470 := by decide +kernel

private theorem ok_root_3_3_2_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_11.r.v).add T3_3.r.v).add T4_3.r.v).add T5_2.r.v) T1_6.l T2_11.r T3_3.r T4_3.r T5_2.r suffix10470 = some suffix10471 := by decide +kernel

private theorem ok_root_3_3_2_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_11.l.v).add T3_3.l.v).add T4_3.l.v).add T5_2.l.v) T1_6.r T2_11.l T3_3.l T4_3.l T5_2.l suffix10471 = some suffix10472 := by decide +kernel

private theorem ok_root_3_3_2_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_11.l.v).add T3_3.l.v).add T4_3.l.v).add T5_2.r.v) T1_6.r T2_11.l T3_3.l T4_3.l T5_2.r suffix10472 = some suffix10473 := by decide +kernel

private theorem ok_root_3_3_2_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_11.l.v).add T3_3.l.v).add T4_3.r.v).add T5_2.l.v) T1_6.r T2_11.l T3_3.l T4_3.r T5_2.l suffix10473 = some suffix10474 := by decide +kernel

private theorem ok_root_3_3_2_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_11.l.v).add T3_3.l.v).add T4_3.r.v).add T5_2.r.v) T1_6.r T2_11.l T3_3.l T4_3.r T5_2.r suffix10474 = some suffix10485 := by decide +kernel

private theorem ok_root_3_3_2_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_11.l.v).add T3_3.r.v).add T4_3.l.v).add T5_2.l.v) T1_6.r T2_11.l T3_3.r T4_3.l T5_2.l suffix10485 = some suffix10485 := by decide +kernel

private theorem ok_root_3_3_2_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_11.l.v).add T3_3.r.v).add T4_3.l.v).add T5_2.r.v) T1_6.r T2_11.l T3_3.r T4_3.l T5_2.r suffix10485 = some suffix10485 := by decide +kernel

private theorem ok_root_3_3_2_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_11.l.v).add T3_3.r.v).add T4_3.r.v).add T5_2.l.v) T1_6.r T2_11.l T3_3.r T4_3.r T5_2.l suffix10485 = some suffix10485 := by decide +kernel

private theorem ok_root_3_3_2_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_11.l.v).add T3_3.r.v).add T4_3.r.v).add T5_2.r.v) T1_6.r T2_11.l T3_3.r T4_3.r T5_2.r suffix10485 = some suffix10485 := by decide +kernel

private theorem ok_root_3_3_2_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_11.r.v).add T3_3.l.v).add T4_3.l.v).add T5_2.l.v) T1_6.r T2_11.r T3_3.l T4_3.l T5_2.l suffix10485 = some suffix10486 := by decide +kernel

private theorem ok_root_3_3_2_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_11.r.v).add T3_3.l.v).add T4_3.l.v).add T5_2.r.v) T1_6.r T2_11.r T3_3.l T4_3.l T5_2.r suffix10486 = some suffix10497 := by decide +kernel

private theorem ok_root_3_3_2_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_11.r.v).add T3_3.l.v).add T4_3.r.v).add T5_2.l.v) T1_6.r T2_11.r T3_3.l T4_3.r T5_2.l suffix10497 = some suffix10511 := by decide +kernel

private theorem ok_root_3_3_2_b27_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.r.l.v).add T3_3.l.l.v).add T4_3.r.l.v).add T5_2.r.l.v) T1_6.r.l T2_11.r.l T3_3.l.l T4_3.r.l T5_2.r.l suffix10512 = some suffix10513 := by decide +kernel

private theorem ok_root_3_3_2_b27_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.r.l.v).add T3_3.l.l.v).add T4_3.r.l.v).add T5_2.r.r.v) T1_6.r.l T2_11.r.l T3_3.l.l T4_3.r.l T5_2.r.r suffix10513 = some suffix10514 := by decide +kernel

private theorem ok_root_3_3_2_b27_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.r.l.v).add T3_3.l.l.v).add T4_3.r.r.v).add T5_2.r.l.v) T1_6.r.l T2_11.r.l T3_3.l.l T4_3.r.r T5_2.r.l suffix10514 = some suffix10515 := by decide +kernel

private theorem ok_root_3_3_2_b27_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.r.l.v).add T3_3.l.l.v).add T4_3.r.r.v).add T5_2.r.r.v) T1_6.r.l T2_11.r.l T3_3.l.l T4_3.r.r T5_2.r.r suffix10515 = some suffix10548 := by decide +kernel

private theorem ok_root_3_3_2_b27_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.r.l.v).add T3_3.l.r.v).add T4_3.r.l.v).add T5_2.r.l.v) T1_6.r.l T2_11.r.l T3_3.l.r T4_3.r.l T5_2.r.l suffix10548 = some suffix10549 := by decide +kernel

private theorem ok_root_3_3_2_b27_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.r.l.v).add T3_3.l.r.v).add T4_3.r.l.v).add T5_2.r.r.v) T1_6.r.l T2_11.r.l T3_3.l.r T4_3.r.l T5_2.r.r suffix10549 = some suffix10550 := by decide +kernel

private theorem ok_root_3_3_2_b27_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.r.l.v).add T3_3.l.r.v).add T4_3.r.r.v).add T5_2.r.l.v) T1_6.r.l T2_11.r.l T3_3.l.r T4_3.r.r T5_2.r.l suffix10550 = some suffix10551 := by decide +kernel

private theorem ok_root_3_3_2_b27_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.r.l.v).add T3_3.l.r.v).add T4_3.r.r.v).add T5_2.r.r.v) T1_6.r.l T2_11.r.l T3_3.l.r T4_3.r.r T5_2.r.r suffix10551 = some suffix10552 := by decide +kernel

private theorem ok_root_3_3_2_b27_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.r.r.v).add T3_3.l.l.v).add T4_3.r.l.v).add T5_2.r.l.v) T1_6.r.l T2_11.r.r T3_3.l.l T4_3.r.l T5_2.r.l suffix10552 = some suffix10553 := by decide +kernel

private theorem ok_root_3_3_2_b27_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.r.r.v).add T3_3.l.l.v).add T4_3.r.l.v).add T5_2.r.r.v) T1_6.r.l T2_11.r.r T3_3.l.l T4_3.r.l T5_2.r.r suffix10553 = some suffix10554 := by decide +kernel

private theorem ok_root_3_3_2_b27_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.r.r.v).add T3_3.l.l.v).add T4_3.r.r.v).add T5_2.r.l.v) T1_6.r.l T2_11.r.r T3_3.l.l T4_3.r.r T5_2.r.l suffix10554 = some suffix10555 := by decide +kernel

private theorem ok_root_3_3_2_b27_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.r.r.v).add T3_3.l.l.v).add T4_3.r.r.v).add T5_2.r.r.v) T1_6.r.l T2_11.r.r T3_3.l.l T4_3.r.r T5_2.r.r suffix10555 = some suffix10588 := by decide +kernel

private theorem ok_root_3_3_2_b27_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.r.r.v).add T3_3.l.r.v).add T4_3.r.l.v).add T5_2.r.l.v) T1_6.r.l T2_11.r.r T3_3.l.r T4_3.r.l T5_2.r.l suffix10588 = some suffix10589 := by decide +kernel

private theorem ok_root_3_3_2_b27_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.r.r.v).add T3_3.l.r.v).add T4_3.r.l.v).add T5_2.r.r.v) T1_6.r.l T2_11.r.r T3_3.l.r T4_3.r.l T5_2.r.r suffix10589 = some suffix10590 := by decide +kernel

private theorem ok_root_3_3_2_b27_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.r.r.v).add T3_3.l.r.v).add T4_3.r.r.v).add T5_2.r.l.v) T1_6.r.l T2_11.r.r T3_3.l.r T4_3.r.r T5_2.r.l suffix10590 = some suffix10591 := by decide +kernel

private theorem ok_root_3_3_2_b27_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.r.r.v).add T3_3.l.r.v).add T4_3.r.r.v).add T5_2.r.r.v) T1_6.r.l T2_11.r.r T3_3.l.r T4_3.r.r T5_2.r.r suffix10591 = some suffix10592 := by decide +kernel

private theorem ok_root_3_3_2_b27_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.r.l.v).add T3_3.l.l.v).add T4_3.r.l.v).add T5_2.r.l.v) T1_6.r.r T2_11.r.l T3_3.l.l T4_3.r.l T5_2.r.l suffix10592 = some suffix10593 := by decide +kernel

private theorem ok_root_3_3_2_b27_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.r.l.v).add T3_3.l.l.v).add T4_3.r.l.v).add T5_2.r.r.v) T1_6.r.r T2_11.r.l T3_3.l.l T4_3.r.l T5_2.r.r suffix10593 = some suffix10594 := by decide +kernel

private theorem ok_root_3_3_2_b27_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.r.l.v).add T3_3.l.l.v).add T4_3.r.r.v).add T5_2.r.l.v) T1_6.r.r T2_11.r.l T3_3.l.l T4_3.r.r T5_2.r.l suffix10594 = some suffix10595 := by decide +kernel

private theorem ok_root_3_3_2_b27_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.r.l.v).add T3_3.l.l.v).add T4_3.r.r.v).add T5_2.r.r.v) T1_6.r.r T2_11.r.l T3_3.l.l T4_3.r.r T5_2.r.r suffix10595 = some suffix10628 := by decide +kernel

private theorem ok_root_3_3_2_b27_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.r.l.v).add T3_3.l.r.v).add T4_3.r.l.v).add T5_2.r.l.v) T1_6.r.r T2_11.r.l T3_3.l.r T4_3.r.l T5_2.r.l suffix10628 = some suffix10629 := by decide +kernel

private theorem ok_root_3_3_2_b27_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.r.l.v).add T3_3.l.r.v).add T4_3.r.l.v).add T5_2.r.r.v) T1_6.r.r T2_11.r.l T3_3.l.r T4_3.r.l T5_2.r.r suffix10629 = some suffix10630 := by decide +kernel

private theorem ok_root_3_3_2_b27_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.r.l.v).add T3_3.l.r.v).add T4_3.r.r.v).add T5_2.r.l.v) T1_6.r.r T2_11.r.l T3_3.l.r T4_3.r.r T5_2.r.l suffix10630 = some suffix10631 := by decide +kernel

private theorem ok_root_3_3_2_b27_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.r.l.v).add T3_3.l.r.v).add T4_3.r.r.v).add T5_2.r.r.v) T1_6.r.r T2_11.r.l T3_3.l.r T4_3.r.r T5_2.r.r suffix10631 = some suffix10632 := by decide +kernel

private theorem ok_root_3_3_2_b27_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.r.r.v).add T3_3.l.l.v).add T4_3.r.l.v).add T5_2.r.l.v) T1_6.r.r T2_11.r.r T3_3.l.l T4_3.r.l T5_2.r.l suffix10632 = some suffix10633 := by decide +kernel

private theorem ok_root_3_3_2_b27_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.r.r.v).add T3_3.l.l.v).add T4_3.r.l.v).add T5_2.r.r.v) T1_6.r.r T2_11.r.r T3_3.l.l T4_3.r.l T5_2.r.r suffix10633 = some suffix10666 := by decide +kernel

private theorem ok_root_3_3_2_b27_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.r.r.v).add T3_3.l.l.v).add T4_3.r.r.v).add T5_2.r.l.v) T1_6.r.r T2_11.r.r T3_3.l.l T4_3.r.r T5_2.r.l suffix10666 = some suffix10699 := by decide +kernel

private theorem ok_root_3_3_2_b27_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.r.r.v).add T3_3.l.l.v).add T4_3.r.r.v).add T5_2.r.r.v) T1_6.r.r T2_11.r.r T3_3.l.l T4_3.r.r T5_2.r.r suffix10699 = some suffix10732 := by decide +kernel

private theorem ok_root_3_3_2_b27_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.r.r.v).add T3_3.l.r.v).add T4_3.r.l.v).add T5_2.r.l.v) T1_6.r.r T2_11.r.r T3_3.l.r T4_3.r.l T5_2.r.l suffix10732 = some suffix10733 := by decide +kernel

private theorem ok_root_3_3_2_b27_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.r.r.v).add T3_3.l.r.v).add T4_3.r.l.v).add T5_2.r.r.v) T1_6.r.r T2_11.r.r T3_3.l.r T4_3.r.l T5_2.r.r suffix10733 = some suffix10734 := by decide +kernel

private theorem ok_root_3_3_2_b27_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.r.r.v).add T3_3.l.r.v).add T4_3.r.r.v).add T5_2.r.l.v) T1_6.r.r T2_11.r.r T3_3.l.r T4_3.r.r T5_2.r.l suffix10734 = some suffix10735 := by decide +kernel

private theorem ok_root_3_3_2_b27_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.r.r.v).add T3_3.l.r.v).add T4_3.r.r.v).add T5_2.r.r.v) T1_6.r.r T2_11.r.r T3_3.l.r T4_3.r.r T5_2.r.r suffix10735 = some suffix10768 := by decide +kernel

private theorem ok_root_3_3_2_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_11.r.v).add T3_3.l.v).add T4_3.r.v).add T5_2.r.v) T1_6.r T2_11.r T3_3.l T4_3.r T5_2.r suffix10511 = some suffix10768 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_6.r T2_11.r T3_3.l T4_3.r T5_2.r suffix10512 = some suffix10768
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10592)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10552)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10548)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10514)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10513)
            · exact ok_root_3_3_2_b27_b0
            · exact ok_root_3_3_2_b27_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10515)
            · exact ok_root_3_3_2_b27_b2
            · exact ok_root_3_3_2_b27_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10550)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10549)
            · exact ok_root_3_3_2_b27_b4
            · exact ok_root_3_3_2_b27_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10551)
            · exact ok_root_3_3_2_b27_b6
            · exact ok_root_3_3_2_b27_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10588)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10554)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10553)
            · exact ok_root_3_3_2_b27_b8
            · exact ok_root_3_3_2_b27_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10555)
            · exact ok_root_3_3_2_b27_b10
            · exact ok_root_3_3_2_b27_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10590)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10589)
            · exact ok_root_3_3_2_b27_b12
            · exact ok_root_3_3_2_b27_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10591)
            · exact ok_root_3_3_2_b27_b14
            · exact ok_root_3_3_2_b27_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10632)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10628)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10594)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10593)
            · exact ok_root_3_3_2_b27_b16
            · exact ok_root_3_3_2_b27_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10595)
            · exact ok_root_3_3_2_b27_b18
            · exact ok_root_3_3_2_b27_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10630)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10629)
            · exact ok_root_3_3_2_b27_b20
            · exact ok_root_3_3_2_b27_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10631)
            · exact ok_root_3_3_2_b27_b22
            · exact ok_root_3_3_2_b27_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10732)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10666)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10633)
            · exact ok_root_3_3_2_b27_b24
            · exact ok_root_3_3_2_b27_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10699)
            · exact ok_root_3_3_2_b27_b26
            · exact ok_root_3_3_2_b27_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10734)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10733)
            · exact ok_root_3_3_2_b27_b28
            · exact ok_root_3_3_2_b27_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10735)
            · exact ok_root_3_3_2_b27_b30
            · exact ok_root_3_3_2_b27_b31

private theorem ok_root_3_3_2_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_11.r.v).add T3_3.r.v).add T4_3.l.v).add T5_2.l.v) T1_6.r T2_11.r T3_3.r T4_3.l T5_2.l suffix10768 = some suffix10768 := by decide +kernel

private theorem ok_root_3_3_2_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_11.r.v).add T3_3.r.v).add T4_3.l.v).add T5_2.r.v) T1_6.r T2_11.r T3_3.r T4_3.l T5_2.r suffix10768 = some suffix10768 := by decide +kernel

private theorem ok_root_3_3_2_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_11.r.v).add T3_3.r.v).add T4_3.r.v).add T5_2.l.v) T1_6.r T2_11.r T3_3.r T4_3.r T5_2.l suffix10768 = some suffix10769 := by decide +kernel

private theorem ok_root_3_3_2_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_11.r.v).add T3_3.r.v).add T4_3.r.v).add T5_2.r.v) T1_6.r T2_11.r T3_3.r T4_3.r T5_2.r suffix10769 = some suffix10774 := by decide +kernel

private theorem ok_root_3_3_2 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_6.v).add T2_11.v).add T3_3.v).add T4_3.v).add T5_2.v) T1_6 T2_11 T3_3 T4_3 T5_2 suffix10448 = some suffix10774 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_6 T2_11 T3_3 T4_3 T5_2 suffix10449 = some suffix10774
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10471)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10453)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10453)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10451)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10450)
            · exact ok_root_3_3_2_b0
            · exact ok_root_3_3_2_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10452)
            · exact ok_root_3_3_2_b2
            · exact ok_root_3_3_2_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10453)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10453)
            · exact ok_root_3_3_2_b4
            · exact ok_root_3_3_2_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10453)
            · exact ok_root_3_3_2_b6
            · exact ok_root_3_3_2_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10470)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10455)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10454)
            · exact ok_root_3_3_2_b8
            · exact ok_root_3_3_2_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10456)
            · exact ok_root_3_3_2_b10
            · exact ok_root_3_3_2_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10470)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10470)
            · exact ok_root_3_3_2_b12
            · exact ok_root_3_3_2_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10470)
            · exact ok_root_3_3_2_b14
            · exact ok_root_3_3_2_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10485)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10485)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10473)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10472)
            · exact ok_root_3_3_2_b16
            · exact ok_root_3_3_2_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10474)
            · exact ok_root_3_3_2_b18
            · exact ok_root_3_3_2_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10485)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10485)
            · exact ok_root_3_3_2_b20
            · exact ok_root_3_3_2_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10485)
            · exact ok_root_3_3_2_b22
            · exact ok_root_3_3_2_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10768)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10497)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10486)
            · exact ok_root_3_3_2_b24
            · exact ok_root_3_3_2_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10511)
            · exact ok_root_3_3_2_b26
            · exact ok_root_3_3_2_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10768)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10768)
            · exact ok_root_3_3_2_b28
            · exact ok_root_3_3_2_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10769)
            · exact ok_root_3_3_2_b30
            · exact ok_root_3_3_2_b31

private theorem ok_root_3_3_3_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_11.l.v).add T3_3.l.v).add T4_3.l.v).add T5_3.l.v) T1_6.l T2_11.l T3_3.l T4_3.l T5_3.l suffix10775 = some suffix10775 := by decide +kernel

private theorem ok_root_3_3_3_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_11.l.v).add T3_3.l.v).add T4_3.l.v).add T5_3.r.v) T1_6.l T2_11.l T3_3.l T4_3.l T5_3.r suffix10775 = some suffix10775 := by decide +kernel

private theorem ok_root_3_3_3_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_11.l.v).add T3_3.l.v).add T4_3.r.v).add T5_3.l.v) T1_6.l T2_11.l T3_3.l T4_3.r T5_3.l suffix10775 = some suffix10780 := by decide +kernel

private theorem ok_root_3_3_3_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_11.l.v).add T3_3.l.v).add T4_3.r.v).add T5_3.r.v) T1_6.l T2_11.l T3_3.l T4_3.r T5_3.r suffix10780 = some suffix10780 := by decide +kernel

private theorem ok_root_3_3_3_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_11.l.v).add T3_3.r.v).add T4_3.l.v).add T5_3.l.v) T1_6.l T2_11.l T3_3.r T4_3.l T5_3.l suffix10780 = some suffix10780 := by decide +kernel

private theorem ok_root_3_3_3_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_11.l.v).add T3_3.r.v).add T4_3.l.v).add T5_3.r.v) T1_6.l T2_11.l T3_3.r T4_3.l T5_3.r suffix10780 = some suffix10780 := by decide +kernel

private theorem ok_root_3_3_3_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_11.l.v).add T3_3.r.v).add T4_3.r.v).add T5_3.l.v) T1_6.l T2_11.l T3_3.r T4_3.r T5_3.l suffix10780 = some suffix10780 := by decide +kernel

private theorem ok_root_3_3_3_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_11.l.v).add T3_3.r.v).add T4_3.r.v).add T5_3.r.v) T1_6.l T2_11.l T3_3.r T4_3.r T5_3.r suffix10780 = some suffix10780 := by decide +kernel

private theorem ok_root_3_3_3_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_11.r.v).add T3_3.l.v).add T4_3.l.v).add T5_3.l.v) T1_6.l T2_11.r T3_3.l T4_3.l T5_3.l suffix10780 = some suffix10780 := by decide +kernel

private theorem ok_root_3_3_3_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_11.r.v).add T3_3.l.v).add T4_3.l.v).add T5_3.r.v) T1_6.l T2_11.r T3_3.l T4_3.l T5_3.r suffix10780 = some suffix10780 := by decide +kernel

private theorem ok_root_3_3_3_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_11.r.v).add T3_3.l.v).add T4_3.r.v).add T5_3.l.v) T1_6.l T2_11.r T3_3.l T4_3.r T5_3.l suffix10780 = some suffix10790 := by decide +kernel

private theorem ok_root_3_3_3_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_11.r.v).add T3_3.l.v).add T4_3.r.v).add T5_3.r.v) T1_6.l T2_11.r T3_3.l T4_3.r T5_3.r suffix10790 = some suffix10791 := by decide +kernel

private theorem ok_root_3_3_3_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_11.r.v).add T3_3.r.v).add T4_3.l.v).add T5_3.l.v) T1_6.l T2_11.r T3_3.r T4_3.l T5_3.l suffix10791 = some suffix10791 := by decide +kernel

private theorem ok_root_3_3_3_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_11.r.v).add T3_3.r.v).add T4_3.l.v).add T5_3.r.v) T1_6.l T2_11.r T3_3.r T4_3.l T5_3.r suffix10791 = some suffix10791 := by decide +kernel

private theorem ok_root_3_3_3_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_11.r.v).add T3_3.r.v).add T4_3.r.v).add T5_3.l.v) T1_6.l T2_11.r T3_3.r T4_3.r T5_3.l suffix10791 = some suffix10792 := by decide +kernel

private theorem ok_root_3_3_3_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_11.r.v).add T3_3.r.v).add T4_3.r.v).add T5_3.r.v) T1_6.l T2_11.r T3_3.r T4_3.r T5_3.r suffix10792 = some suffix10792 := by decide +kernel

private theorem ok_root_3_3_3_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_11.l.v).add T3_3.l.v).add T4_3.l.v).add T5_3.l.v) T1_6.r T2_11.l T3_3.l T4_3.l T5_3.l suffix10792 = some suffix10792 := by decide +kernel

private theorem ok_root_3_3_3_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_11.l.v).add T3_3.l.v).add T4_3.l.v).add T5_3.r.v) T1_6.r T2_11.l T3_3.l T4_3.l T5_3.r suffix10792 = some suffix10792 := by decide +kernel

private theorem ok_root_3_3_3_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_11.l.v).add T3_3.l.v).add T4_3.r.v).add T5_3.l.v) T1_6.r T2_11.l T3_3.l T4_3.r T5_3.l suffix10792 = some suffix10801 := by decide +kernel

private theorem ok_root_3_3_3_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_11.l.v).add T3_3.l.v).add T4_3.r.v).add T5_3.r.v) T1_6.r T2_11.l T3_3.l T4_3.r T5_3.r suffix10801 = some suffix10802 := by decide +kernel

private theorem ok_root_3_3_3_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_11.l.v).add T3_3.r.v).add T4_3.l.v).add T5_3.l.v) T1_6.r T2_11.l T3_3.r T4_3.l T5_3.l suffix10802 = some suffix10802 := by decide +kernel

private theorem ok_root_3_3_3_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_11.l.v).add T3_3.r.v).add T4_3.l.v).add T5_3.r.v) T1_6.r T2_11.l T3_3.r T4_3.l T5_3.r suffix10802 = some suffix10802 := by decide +kernel

private theorem ok_root_3_3_3_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_11.l.v).add T3_3.r.v).add T4_3.r.v).add T5_3.l.v) T1_6.r T2_11.l T3_3.r T4_3.r T5_3.l suffix10802 = some suffix10802 := by decide +kernel

private theorem ok_root_3_3_3_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_11.l.v).add T3_3.r.v).add T4_3.r.v).add T5_3.r.v) T1_6.r T2_11.l T3_3.r T4_3.r T5_3.r suffix10802 = some suffix10802 := by decide +kernel

private theorem ok_root_3_3_3_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_11.r.v).add T3_3.l.v).add T4_3.l.v).add T5_3.l.v) T1_6.r T2_11.r T3_3.l T4_3.l T5_3.l suffix10802 = some suffix10805 := by decide +kernel

private theorem ok_root_3_3_3_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_11.r.v).add T3_3.l.v).add T4_3.l.v).add T5_3.r.v) T1_6.r T2_11.r T3_3.l T4_3.l T5_3.r suffix10805 = some suffix10805 := by decide +kernel

private theorem ok_root_3_3_3_b26_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.r.l.v).add T3_3.l.l.v).add T4_3.r.l.v).add T5_3.l.l.v) T1_6.r.l T2_11.r.l T3_3.l.l T4_3.r.l T5_3.l.l suffix10806 = some suffix10807 := by decide +kernel

private theorem ok_root_3_3_3_b26_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.r.l.v).add T3_3.l.l.v).add T4_3.r.l.v).add T5_3.l.r.v) T1_6.r.l T2_11.r.l T3_3.l.l T4_3.r.l T5_3.l.r suffix10807 = some suffix10808 := by decide +kernel

private theorem ok_root_3_3_3_b26_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.r.l.v).add T3_3.l.l.v).add T4_3.r.r.v).add T5_3.l.l.v) T1_6.r.l T2_11.r.l T3_3.l.l T4_3.r.r T5_3.l.l suffix10808 = some suffix10841 := by decide +kernel

private theorem ok_root_3_3_3_b26_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.r.l.v).add T3_3.l.l.v).add T4_3.r.r.v).add T5_3.l.r.v) T1_6.r.l T2_11.r.l T3_3.l.l T4_3.r.r T5_3.l.r suffix10841 = some suffix10861 := by decide +kernel

private theorem ok_root_3_3_3_b26_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.r.l.v).add T3_3.l.r.v).add T4_3.r.l.v).add T5_3.l.l.v) T1_6.r.l T2_11.r.l T3_3.l.r T4_3.r.l T5_3.l.l suffix10861 = some suffix10862 := by decide +kernel

private theorem ok_root_3_3_3_b26_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.r.l.v).add T3_3.l.r.v).add T4_3.r.l.v).add T5_3.l.r.v) T1_6.r.l T2_11.r.l T3_3.l.r T4_3.r.l T5_3.l.r suffix10862 = some suffix10862 := by decide +kernel

private theorem ok_root_3_3_3_b26_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.r.l.v).add T3_3.l.r.v).add T4_3.r.r.v).add T5_3.l.l.v) T1_6.r.l T2_11.r.l T3_3.l.r T4_3.r.r T5_3.l.l suffix10862 = some suffix10863 := by decide +kernel

private theorem ok_root_3_3_3_b26_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.r.l.v).add T3_3.l.r.v).add T4_3.r.r.v).add T5_3.l.r.v) T1_6.r.l T2_11.r.l T3_3.l.r T4_3.r.r T5_3.l.r suffix10863 = some suffix10864 := by decide +kernel

private theorem ok_root_3_3_3_b26_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.r.r.v).add T3_3.l.l.v).add T4_3.r.l.v).add T5_3.l.l.v) T1_6.r.l T2_11.r.r T3_3.l.l T4_3.r.l T5_3.l.l suffix10864 = some suffix10865 := by decide +kernel

private theorem ok_root_3_3_3_b26_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.r.r.v).add T3_3.l.l.v).add T4_3.r.l.v).add T5_3.l.r.v) T1_6.r.l T2_11.r.r T3_3.l.l T4_3.r.l T5_3.l.r suffix10865 = some suffix10866 := by decide +kernel

private theorem ok_root_3_3_3_b26_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.r.r.v).add T3_3.l.l.v).add T4_3.r.r.v).add T5_3.l.l.v) T1_6.r.l T2_11.r.r T3_3.l.l T4_3.r.r T5_3.l.l suffix10866 = some suffix10899 := by decide +kernel

private theorem ok_root_3_3_3_b26_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.r.r.v).add T3_3.l.l.v).add T4_3.r.r.v).add T5_3.l.r.v) T1_6.r.l T2_11.r.r T3_3.l.l T4_3.r.r T5_3.l.r suffix10899 = some suffix10922 := by decide +kernel

private theorem ok_root_3_3_3_b26_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.r.r.v).add T3_3.l.r.v).add T4_3.r.l.v).add T5_3.l.l.v) T1_6.r.l T2_11.r.r T3_3.l.r T4_3.r.l T5_3.l.l suffix10922 = some suffix10923 := by decide +kernel

private theorem ok_root_3_3_3_b26_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.r.r.v).add T3_3.l.r.v).add T4_3.r.l.v).add T5_3.l.r.v) T1_6.r.l T2_11.r.r T3_3.l.r T4_3.r.l T5_3.l.r suffix10923 = some suffix10923 := by decide +kernel

private theorem ok_root_3_3_3_b26_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.r.r.v).add T3_3.l.r.v).add T4_3.r.r.v).add T5_3.l.l.v) T1_6.r.l T2_11.r.r T3_3.l.r T4_3.r.r T5_3.l.l suffix10923 = some suffix10924 := by decide +kernel

private theorem ok_root_3_3_3_b26_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.r.r.v).add T3_3.l.r.v).add T4_3.r.r.v).add T5_3.l.r.v) T1_6.r.l T2_11.r.r T3_3.l.r T4_3.r.r T5_3.l.r suffix10924 = some suffix10925 := by decide +kernel

private theorem ok_root_3_3_3_b26_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.r.l.v).add T3_3.l.l.v).add T4_3.r.l.v).add T5_3.l.l.v) T1_6.r.r T2_11.r.l T3_3.l.l T4_3.r.l T5_3.l.l suffix10925 = some suffix10926 := by decide +kernel

private theorem ok_root_3_3_3_b26_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.r.l.v).add T3_3.l.l.v).add T4_3.r.l.v).add T5_3.l.r.v) T1_6.r.r T2_11.r.l T3_3.l.l T4_3.r.l T5_3.l.r suffix10926 = some suffix10927 := by decide +kernel

private theorem ok_root_3_3_3_b26_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.r.l.v).add T3_3.l.l.v).add T4_3.r.r.v).add T5_3.l.l.v) T1_6.r.r T2_11.r.l T3_3.l.l T4_3.r.r T5_3.l.l suffix10927 = some suffix10960 := by decide +kernel

private theorem ok_root_3_3_3_b26_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.r.l.v).add T3_3.l.l.v).add T4_3.r.r.v).add T5_3.l.r.v) T1_6.r.r T2_11.r.l T3_3.l.l T4_3.r.r T5_3.l.r suffix10960 = some suffix10961 := by decide +kernel

private theorem ok_root_3_3_3_b26_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.r.l.v).add T3_3.l.r.v).add T4_3.r.l.v).add T5_3.l.l.v) T1_6.r.r T2_11.r.l T3_3.l.r T4_3.r.l T5_3.l.l suffix10961 = some suffix10962 := by decide +kernel

private theorem ok_root_3_3_3_b26_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.r.l.v).add T3_3.l.r.v).add T4_3.r.l.v).add T5_3.l.r.v) T1_6.r.r T2_11.r.l T3_3.l.r T4_3.r.l T5_3.l.r suffix10962 = some suffix10962 := by decide +kernel

private theorem ok_root_3_3_3_b26_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.r.l.v).add T3_3.l.r.v).add T4_3.r.r.v).add T5_3.l.l.v) T1_6.r.r T2_11.r.l T3_3.l.r T4_3.r.r T5_3.l.l suffix10962 = some suffix10963 := by decide +kernel

private theorem ok_root_3_3_3_b26_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.r.l.v).add T3_3.l.r.v).add T4_3.r.r.v).add T5_3.l.r.v) T1_6.r.r T2_11.r.l T3_3.l.r T4_3.r.r T5_3.l.r suffix10963 = some suffix10964 := by decide +kernel

private theorem ok_root_3_3_3_b26_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.r.r.v).add T3_3.l.l.v).add T4_3.r.l.v).add T5_3.l.l.v) T1_6.r.r T2_11.r.r T3_3.l.l T4_3.r.l T5_3.l.l suffix10964 = some suffix10965 := by decide +kernel

private theorem ok_root_3_3_3_b26_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.r.r.v).add T3_3.l.l.v).add T4_3.r.l.v).add T5_3.l.r.v) T1_6.r.r T2_11.r.r T3_3.l.l T4_3.r.l T5_3.l.r suffix10965 = some suffix10966 := by decide +kernel

private theorem ok_root_3_3_3_b26_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.r.r.v).add T3_3.l.l.v).add T4_3.r.r.v).add T5_3.l.l.v) T1_6.r.r T2_11.r.r T3_3.l.l T4_3.r.r T5_3.l.l suffix10966 = some suffix10999 := by decide +kernel

private theorem ok_root_3_3_3_b26_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.r.r.v).add T3_3.l.l.v).add T4_3.r.r.v).add T5_3.l.r.v) T1_6.r.r T2_11.r.r T3_3.l.l T4_3.r.r T5_3.l.r suffix10999 = some suffix11032 := by decide +kernel

private theorem ok_root_3_3_3_b26_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.r.r.v).add T3_3.l.r.v).add T4_3.r.l.v).add T5_3.l.l.v) T1_6.r.r T2_11.r.r T3_3.l.r T4_3.r.l T5_3.l.l suffix11032 = some suffix11033 := by decide +kernel

private theorem ok_root_3_3_3_b26_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.r.r.v).add T3_3.l.r.v).add T4_3.r.l.v).add T5_3.l.r.v) T1_6.r.r T2_11.r.r T3_3.l.r T4_3.r.l T5_3.l.r suffix11033 = some suffix11033 := by decide +kernel

private theorem ok_root_3_3_3_b26_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.r.r.v).add T3_3.l.r.v).add T4_3.r.r.v).add T5_3.l.l.v) T1_6.r.r T2_11.r.r T3_3.l.r T4_3.r.r T5_3.l.l suffix11033 = some suffix11064 := by decide +kernel

private theorem ok_root_3_3_3_b26_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.r.r.v).add T3_3.l.r.v).add T4_3.r.r.v).add T5_3.l.r.v) T1_6.r.r T2_11.r.r T3_3.l.r T4_3.r.r T5_3.l.r suffix11064 = some suffix11065 := by decide +kernel

private theorem ok_root_3_3_3_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_11.r.v).add T3_3.l.v).add T4_3.r.v).add T5_3.l.v) T1_6.r T2_11.r T3_3.l T4_3.r T5_3.l suffix10805 = some suffix11065 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_6.r T2_11.r T3_3.l T4_3.r T5_3.l suffix10806 = some suffix11065
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10925)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10864)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10861)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10808)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10807)
            · exact ok_root_3_3_3_b26_b0
            · exact ok_root_3_3_3_b26_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10841)
            · exact ok_root_3_3_3_b26_b2
            · exact ok_root_3_3_3_b26_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10862)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10862)
            · exact ok_root_3_3_3_b26_b4
            · exact ok_root_3_3_3_b26_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10863)
            · exact ok_root_3_3_3_b26_b6
            · exact ok_root_3_3_3_b26_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10922)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10866)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10865)
            · exact ok_root_3_3_3_b26_b8
            · exact ok_root_3_3_3_b26_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10899)
            · exact ok_root_3_3_3_b26_b10
            · exact ok_root_3_3_3_b26_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10923)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10923)
            · exact ok_root_3_3_3_b26_b12
            · exact ok_root_3_3_3_b26_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10924)
            · exact ok_root_3_3_3_b26_b14
            · exact ok_root_3_3_3_b26_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10964)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10961)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10927)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10926)
            · exact ok_root_3_3_3_b26_b16
            · exact ok_root_3_3_3_b26_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10960)
            · exact ok_root_3_3_3_b26_b18
            · exact ok_root_3_3_3_b26_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10962)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10962)
            · exact ok_root_3_3_3_b26_b20
            · exact ok_root_3_3_3_b26_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10963)
            · exact ok_root_3_3_3_b26_b22
            · exact ok_root_3_3_3_b26_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11032)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10966)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10965)
            · exact ok_root_3_3_3_b26_b24
            · exact ok_root_3_3_3_b26_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10999)
            · exact ok_root_3_3_3_b26_b26
            · exact ok_root_3_3_3_b26_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11033)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11033)
            · exact ok_root_3_3_3_b26_b28
            · exact ok_root_3_3_3_b26_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11064)
            · exact ok_root_3_3_3_b26_b30
            · exact ok_root_3_3_3_b26_b31

private theorem ok_root_3_3_3_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_11.r.v).add T3_3.l.v).add T4_3.r.v).add T5_3.r.v) T1_6.r T2_11.r T3_3.l T4_3.r T5_3.r suffix11065 = some suffix11071 := by decide +kernel

private theorem ok_root_3_3_3_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_11.r.v).add T3_3.r.v).add T4_3.l.v).add T5_3.l.v) T1_6.r T2_11.r T3_3.r T4_3.l T5_3.l suffix11071 = some suffix11071 := by decide +kernel

private theorem ok_root_3_3_3_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_11.r.v).add T3_3.r.v).add T4_3.l.v).add T5_3.r.v) T1_6.r T2_11.r T3_3.r T4_3.l T5_3.r suffix11071 = some suffix11071 := by decide +kernel

private theorem ok_root_3_3_3_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_11.r.v).add T3_3.r.v).add T4_3.r.v).add T5_3.l.v) T1_6.r T2_11.r T3_3.r T4_3.r T5_3.l suffix11071 = some suffix11075 := by decide +kernel

private theorem ok_root_3_3_3_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_11.r.v).add T3_3.r.v).add T4_3.r.v).add T5_3.r.v) T1_6.r T2_11.r T3_3.r T4_3.r T5_3.r suffix11075 = some suffix11075 := by decide +kernel

private theorem ok_root_3_3_3 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_6.v).add T2_11.v).add T3_3.v).add T4_3.v).add T5_3.v) T1_6 T2_11 T3_3 T4_3 T5_3 suffix10774 = some suffix11075 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_6 T2_11 T3_3 T4_3 T5_3 suffix10775 = some suffix11075
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10792)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10780)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10780)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10775)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10775)
            · exact ok_root_3_3_3_b0
            · exact ok_root_3_3_3_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10780)
            · exact ok_root_3_3_3_b2
            · exact ok_root_3_3_3_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10780)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10780)
            · exact ok_root_3_3_3_b4
            · exact ok_root_3_3_3_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10780)
            · exact ok_root_3_3_3_b6
            · exact ok_root_3_3_3_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10791)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10780)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10780)
            · exact ok_root_3_3_3_b8
            · exact ok_root_3_3_3_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10790)
            · exact ok_root_3_3_3_b10
            · exact ok_root_3_3_3_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10791)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10791)
            · exact ok_root_3_3_3_b12
            · exact ok_root_3_3_3_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10792)
            · exact ok_root_3_3_3_b14
            · exact ok_root_3_3_3_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10802)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10802)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10792)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10792)
            · exact ok_root_3_3_3_b16
            · exact ok_root_3_3_3_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10801)
            · exact ok_root_3_3_3_b18
            · exact ok_root_3_3_3_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10802)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10802)
            · exact ok_root_3_3_3_b20
            · exact ok_root_3_3_3_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10802)
            · exact ok_root_3_3_3_b22
            · exact ok_root_3_3_3_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11071)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10805)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10805)
            · exact ok_root_3_3_3_b24
            · exact ok_root_3_3_3_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11065)
            · exact ok_root_3_3_3_b26
            · exact ok_root_3_3_3_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11071)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11071)
            · exact ok_root_3_3_3_b28
            · exact ok_root_3_3_3_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11075)
            · exact ok_root_3_3_3_b30
            · exact ok_root_3_3_3_b31

private theorem ok_root_3_3_4 : run_root_3_3 T5_4 suffix11075 = some suffix11076 := by decide +kernel

private theorem ok_root_3_3_5 : run_root_3_3 T5_5 suffix11076 = some suffix11076 := by decide +kernel

private theorem ok_root_3_3_6 : run_root_3_3 T5_6 suffix11076 = some suffix11076 := by decide +kernel

private theorem ok_root_3_3_7 : run_root_3_3 T5_7 suffix11076 = some suffix11076 := by decide +kernel

private theorem ok_root_3_3_8 : run_root_3_3 T5_8 suffix11076 = some suffix11076 := by decide +kernel

private theorem ok_root_3_3_9 : run_root_3_3 T5_9 suffix11076 = some suffix11076 := by decide +kernel

private theorem ok_root_3_3_10 : run_root_3_3 T5_10 suffix11076 = some suffix11076 := by decide +kernel

private theorem ok_root_3_3_11 : run_root_3_3 T5_11 suffix11076 = some suffix11076 := by decide +kernel

private theorem ok_root_3_3 : run_root_3 T4_3 suffix10445 = some suffix11076 := by
  have h12 : allH [] run_root_3_3 suffix11076 = some suffix11076 := rfl
  have h11 := prepend (f := run_root_3_3) ok_root_3_3_11 h12
  have h10 := prepend (f := run_root_3_3) ok_root_3_3_10 h11
  have h9 := prepend (f := run_root_3_3) ok_root_3_3_9 h10
  have h8 := prepend (f := run_root_3_3) ok_root_3_3_8 h9
  have h7 := prepend (f := run_root_3_3) ok_root_3_3_7 h8
  have h6 := prepend (f := run_root_3_3) ok_root_3_3_6 h7
  have h5 := prepend (f := run_root_3_3) ok_root_3_3_5 h6
  have h4 := prepend (f := run_root_3_3) ok_root_3_3_4 h5
  have h3 := prepend (f := run_root_3_3) ok_root_3_3_3 h4
  have h2 := prepend (f := run_root_3_3) ok_root_3_3_2 h3
  have h1 := prepend (f := run_root_3_3) ok_root_3_3_1 h2
  have h0 := prepend (f := run_root_3_3) ok_root_3_3_0 h1
  exact h0

private noncomputable def run_root_3_4 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_6.v).add T2_11.v).add T3_3.v).add T4_4.v).add v.v) T1_6 T2_11 T3_3 T4_4 v

private theorem ok_root_3_4_0 : run_root_3_4 T5_0 suffix11076 = some suffix11076 := by decide +kernel

private theorem ok_root_3_4_1 : run_root_3_4 T5_1 suffix11076 = some suffix11077 := by decide +kernel

private theorem ok_root_3_4_2_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_11.l.v).add T3_3.l.v).add T4_4.l.v).add T5_2.l.v) T1_6.l T2_11.l T3_3.l T4_4.l T5_2.l suffix11078 = some suffix11078 := by decide +kernel

private theorem ok_root_3_4_2_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_11.l.v).add T3_3.l.v).add T4_4.l.v).add T5_2.r.v) T1_6.l T2_11.l T3_3.l T4_4.l T5_2.r suffix11078 = some suffix11079 := by decide +kernel

private theorem ok_root_3_4_2_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_11.l.v).add T3_3.l.v).add T4_4.r.v).add T5_2.l.v) T1_6.l T2_11.l T3_3.l T4_4.r T5_2.l suffix11079 = some suffix11079 := by decide +kernel

private theorem ok_root_3_4_2_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_11.l.v).add T3_3.l.v).add T4_4.r.v).add T5_2.r.v) T1_6.l T2_11.l T3_3.l T4_4.r T5_2.r suffix11079 = some suffix11080 := by decide +kernel

private theorem ok_root_3_4_2_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_11.l.v).add T3_3.r.v).add T4_4.l.v).add T5_2.l.v) T1_6.l T2_11.l T3_3.r T4_4.l T5_2.l suffix11080 = some suffix11080 := by decide +kernel

private theorem ok_root_3_4_2_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_11.l.v).add T3_3.r.v).add T4_4.l.v).add T5_2.r.v) T1_6.l T2_11.l T3_3.r T4_4.l T5_2.r suffix11080 = some suffix11080 := by decide +kernel

private theorem ok_root_3_4_2_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_11.l.v).add T3_3.r.v).add T4_4.r.v).add T5_2.l.v) T1_6.l T2_11.l T3_3.r T4_4.r T5_2.l suffix11080 = some suffix11080 := by decide +kernel

private theorem ok_root_3_4_2_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_11.l.v).add T3_3.r.v).add T4_4.r.v).add T5_2.r.v) T1_6.l T2_11.l T3_3.r T4_4.r T5_2.r suffix11080 = some suffix11080 := by decide +kernel

private theorem ok_root_3_4_2_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_11.r.v).add T3_3.l.v).add T4_4.l.v).add T5_2.l.v) T1_6.l T2_11.r T3_3.l T4_4.l T5_2.l suffix11080 = some suffix11081 := by decide +kernel

private theorem ok_root_3_4_2_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_11.r.v).add T3_3.l.v).add T4_4.l.v).add T5_2.r.v) T1_6.l T2_11.r T3_3.l T4_4.l T5_2.r suffix11081 = some suffix11096 := by decide +kernel

private theorem ok_root_3_4_2_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_11.r.v).add T3_3.l.v).add T4_4.r.v).add T5_2.l.v) T1_6.l T2_11.r T3_3.l T4_4.r T5_2.l suffix11096 = some suffix11096 := by decide +kernel

private theorem ok_root_3_4_2_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_11.r.v).add T3_3.l.v).add T4_4.r.v).add T5_2.r.v) T1_6.l T2_11.r T3_3.l T4_4.r T5_2.r suffix11096 = some suffix11097 := by decide +kernel

private theorem ok_root_3_4_2_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_11.r.v).add T3_3.r.v).add T4_4.l.v).add T5_2.l.v) T1_6.l T2_11.r T3_3.r T4_4.l T5_2.l suffix11097 = some suffix11097 := by decide +kernel

private theorem ok_root_3_4_2_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_11.r.v).add T3_3.r.v).add T4_4.l.v).add T5_2.r.v) T1_6.l T2_11.r T3_3.r T4_4.l T5_2.r suffix11097 = some suffix11098 := by decide +kernel

private theorem ok_root_3_4_2_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_11.r.v).add T3_3.r.v).add T4_4.r.v).add T5_2.l.v) T1_6.l T2_11.r T3_3.r T4_4.r T5_2.l suffix11098 = some suffix11098 := by decide +kernel

private theorem ok_root_3_4_2_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_11.r.v).add T3_3.r.v).add T4_4.r.v).add T5_2.r.v) T1_6.l T2_11.r T3_3.r T4_4.r T5_2.r suffix11098 = some suffix11099 := by decide +kernel

private theorem ok_root_3_4_2_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_11.l.v).add T3_3.l.v).add T4_4.l.v).add T5_2.l.v) T1_6.r T2_11.l T3_3.l T4_4.l T5_2.l suffix11099 = some suffix11099 := by decide +kernel

private theorem ok_root_3_4_2_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_11.l.v).add T3_3.l.v).add T4_4.l.v).add T5_2.r.v) T1_6.r T2_11.l T3_3.l T4_4.l T5_2.r suffix11099 = some suffix11109 := by decide +kernel

private theorem ok_root_3_4_2_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_11.l.v).add T3_3.l.v).add T4_4.r.v).add T5_2.l.v) T1_6.r T2_11.l T3_3.l T4_4.r T5_2.l suffix11109 = some suffix11109 := by decide +kernel

private theorem ok_root_3_4_2_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_11.l.v).add T3_3.l.v).add T4_4.r.v).add T5_2.r.v) T1_6.r T2_11.l T3_3.l T4_4.r T5_2.r suffix11109 = some suffix11110 := by decide +kernel

private theorem ok_root_3_4_2_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_11.l.v).add T3_3.r.v).add T4_4.l.v).add T5_2.l.v) T1_6.r T2_11.l T3_3.r T4_4.l T5_2.l suffix11110 = some suffix11110 := by decide +kernel

private theorem ok_root_3_4_2_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_11.l.v).add T3_3.r.v).add T4_4.l.v).add T5_2.r.v) T1_6.r T2_11.l T3_3.r T4_4.l T5_2.r suffix11110 = some suffix11111 := by decide +kernel

private theorem ok_root_3_4_2_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_11.l.v).add T3_3.r.v).add T4_4.r.v).add T5_2.l.v) T1_6.r T2_11.l T3_3.r T4_4.r T5_2.l suffix11111 = some suffix11111 := by decide +kernel

private theorem ok_root_3_4_2_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_11.l.v).add T3_3.r.v).add T4_4.r.v).add T5_2.r.v) T1_6.r T2_11.l T3_3.r T4_4.r T5_2.r suffix11111 = some suffix11111 := by decide +kernel

private theorem ok_root_3_4_2_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_11.r.v).add T3_3.l.v).add T4_4.l.v).add T5_2.l.v) T1_6.r T2_11.r T3_3.l T4_4.l T5_2.l suffix11111 = some suffix11112 := by decide +kernel

private theorem ok_root_3_4_2_b25_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.r.l.v).add T3_3.l.l.v).add T4_4.l.l.v).add T5_2.r.l.v) T1_6.r.l T2_11.r.l T3_3.l.l T4_4.l.l T5_2.r.l suffix11113 = some suffix11114 := by decide +kernel

private theorem ok_root_3_4_2_b25_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.r.l.v).add T3_3.l.l.v).add T4_4.l.l.v).add T5_2.r.r.v) T1_6.r.l T2_11.r.l T3_3.l.l T4_4.l.l T5_2.r.r suffix11114 = some suffix11147 := by decide +kernel

private theorem ok_root_3_4_2_b25_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.r.l.v).add T3_3.l.l.v).add T4_4.l.r.v).add T5_2.r.l.v) T1_6.r.l T2_11.r.l T3_3.l.l T4_4.l.r T5_2.r.l suffix11147 = some suffix11148 := by decide +kernel

private theorem ok_root_3_4_2_b25_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.r.l.v).add T3_3.l.l.v).add T4_4.l.r.v).add T5_2.r.r.v) T1_6.r.l T2_11.r.l T3_3.l.l T4_4.l.r T5_2.r.r suffix11148 = some suffix11173 := by decide +kernel

private theorem ok_root_3_4_2_b25_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.r.l.v).add T3_3.l.r.v).add T4_4.l.l.v).add T5_2.r.l.v) T1_6.r.l T2_11.r.l T3_3.l.r T4_4.l.l T5_2.r.l suffix11173 = some suffix11174 := by decide +kernel

private theorem ok_root_3_4_2_b25_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.r.l.v).add T3_3.l.r.v).add T4_4.l.l.v).add T5_2.r.r.v) T1_6.r.l T2_11.r.l T3_3.l.r T4_4.l.l T5_2.r.r suffix11174 = some suffix11175 := by decide +kernel

private theorem ok_root_3_4_2_b25_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.r.l.v).add T3_3.l.r.v).add T4_4.l.r.v).add T5_2.r.l.v) T1_6.r.l T2_11.r.l T3_3.l.r T4_4.l.r T5_2.r.l suffix11175 = some suffix11176 := by decide +kernel

private theorem ok_root_3_4_2_b25_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.r.l.v).add T3_3.l.r.v).add T4_4.l.r.v).add T5_2.r.r.v) T1_6.r.l T2_11.r.l T3_3.l.r T4_4.l.r T5_2.r.r suffix11176 = some suffix11177 := by decide +kernel

private theorem ok_root_3_4_2_b25_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.r.r.v).add T3_3.l.l.v).add T4_4.l.l.v).add T5_2.r.l.v) T1_6.r.l T2_11.r.r T3_3.l.l T4_4.l.l T5_2.r.l suffix11177 = some suffix11178 := by decide +kernel

private theorem ok_root_3_4_2_b25_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.r.r.v).add T3_3.l.l.v).add T4_4.l.l.v).add T5_2.r.r.v) T1_6.r.l T2_11.r.r T3_3.l.l T4_4.l.l T5_2.r.r suffix11178 = some suffix11211 := by decide +kernel

private theorem ok_root_3_4_2_b25_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.r.r.v).add T3_3.l.l.v).add T4_4.l.r.v).add T5_2.r.l.v) T1_6.r.l T2_11.r.r T3_3.l.l T4_4.l.r T5_2.r.l suffix11211 = some suffix11212 := by decide +kernel

private theorem ok_root_3_4_2_b25_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.r.r.v).add T3_3.l.l.v).add T4_4.l.r.v).add T5_2.r.r.v) T1_6.r.l T2_11.r.r T3_3.l.l T4_4.l.r T5_2.r.r suffix11212 = some suffix11244 := by decide +kernel

private theorem ok_root_3_4_2_b25_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.r.r.v).add T3_3.l.r.v).add T4_4.l.l.v).add T5_2.r.l.v) T1_6.r.l T2_11.r.r T3_3.l.r T4_4.l.l T5_2.r.l suffix11244 = some suffix11245 := by decide +kernel

private theorem ok_root_3_4_2_b25_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.r.r.v).add T3_3.l.r.v).add T4_4.l.l.v).add T5_2.r.r.v) T1_6.r.l T2_11.r.r T3_3.l.r T4_4.l.l T5_2.r.r suffix11245 = some suffix11246 := by decide +kernel

private theorem ok_root_3_4_2_b25_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.r.r.v).add T3_3.l.r.v).add T4_4.l.r.v).add T5_2.r.l.v) T1_6.r.l T2_11.r.r T3_3.l.r T4_4.l.r T5_2.r.l suffix11246 = some suffix11247 := by decide +kernel

private theorem ok_root_3_4_2_b25_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.r.r.v).add T3_3.l.r.v).add T4_4.l.r.v).add T5_2.r.r.v) T1_6.r.l T2_11.r.r T3_3.l.r T4_4.l.r T5_2.r.r suffix11247 = some suffix11248 := by decide +kernel

private theorem ok_root_3_4_2_b25_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.r.l.v).add T3_3.l.l.v).add T4_4.l.l.v).add T5_2.r.l.v) T1_6.r.r T2_11.r.l T3_3.l.l T4_4.l.l T5_2.r.l suffix11248 = some suffix11249 := by decide +kernel

private theorem ok_root_3_4_2_b25_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.r.l.v).add T3_3.l.l.v).add T4_4.l.l.v).add T5_2.r.r.v) T1_6.r.r T2_11.r.l T3_3.l.l T4_4.l.l T5_2.r.r suffix11249 = some suffix11282 := by decide +kernel

private theorem ok_root_3_4_2_b25_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.r.l.v).add T3_3.l.l.v).add T4_4.l.r.v).add T5_2.r.l.v) T1_6.r.r T2_11.r.l T3_3.l.l T4_4.l.r T5_2.r.l suffix11282 = some suffix11283 := by decide +kernel

private theorem ok_root_3_4_2_b25_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.r.l.v).add T3_3.l.l.v).add T4_4.l.r.v).add T5_2.r.r.v) T1_6.r.r T2_11.r.l T3_3.l.l T4_4.l.r T5_2.r.r suffix11283 = some suffix11312 := by decide +kernel

private theorem ok_root_3_4_2_b25_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.r.l.v).add T3_3.l.r.v).add T4_4.l.l.v).add T5_2.r.l.v) T1_6.r.r T2_11.r.l T3_3.l.r T4_4.l.l T5_2.r.l suffix11312 = some suffix11313 := by decide +kernel

private theorem ok_root_3_4_2_b25_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.r.l.v).add T3_3.l.r.v).add T4_4.l.l.v).add T5_2.r.r.v) T1_6.r.r T2_11.r.l T3_3.l.r T4_4.l.l T5_2.r.r suffix11313 = some suffix11314 := by decide +kernel

private theorem ok_root_3_4_2_b25_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.r.l.v).add T3_3.l.r.v).add T4_4.l.r.v).add T5_2.r.l.v) T1_6.r.r T2_11.r.l T3_3.l.r T4_4.l.r T5_2.r.l suffix11314 = some suffix11315 := by decide +kernel

private theorem ok_root_3_4_2_b25_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.r.l.v).add T3_3.l.r.v).add T4_4.l.r.v).add T5_2.r.r.v) T1_6.r.r T2_11.r.l T3_3.l.r T4_4.l.r T5_2.r.r suffix11315 = some suffix11316 := by decide +kernel

private theorem ok_root_3_4_2_b25_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.r.r.v).add T3_3.l.l.v).add T4_4.l.l.v).add T5_2.r.l.v) T1_6.r.r T2_11.r.r T3_3.l.l T4_4.l.l T5_2.r.l suffix11316 = some suffix11317 := by decide +kernel

private theorem ok_root_3_4_2_b25_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.r.r.v).add T3_3.l.l.v).add T4_4.l.l.v).add T5_2.r.r.v) T1_6.r.r T2_11.r.r T3_3.l.l T4_4.l.l T5_2.r.r suffix11317 = some suffix11350 := by decide +kernel

private theorem ok_root_3_4_2_b25_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.r.r.v).add T3_3.l.l.v).add T4_4.l.r.v).add T5_2.r.l.v) T1_6.r.r T2_11.r.r T3_3.l.l T4_4.l.r T5_2.r.l suffix11350 = some suffix11351 := by decide +kernel

private theorem ok_root_3_4_2_b25_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.r.r.v).add T3_3.l.l.v).add T4_4.l.r.v).add T5_2.r.r.v) T1_6.r.r T2_11.r.r T3_3.l.l T4_4.l.r T5_2.r.r suffix11351 = some suffix11384 := by decide +kernel

private theorem ok_root_3_4_2_b25_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.r.r.v).add T3_3.l.r.v).add T4_4.l.l.v).add T5_2.r.l.v) T1_6.r.r T2_11.r.r T3_3.l.r T4_4.l.l T5_2.r.l suffix11384 = some suffix11385 := by decide +kernel

private theorem ok_root_3_4_2_b25_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.r.r.v).add T3_3.l.r.v).add T4_4.l.l.v).add T5_2.r.r.v) T1_6.r.r T2_11.r.r T3_3.l.r T4_4.l.l T5_2.r.r suffix11385 = some suffix11418 := by decide +kernel

private theorem ok_root_3_4_2_b25_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.r.r.v).add T3_3.l.r.v).add T4_4.l.r.v).add T5_2.r.l.v) T1_6.r.r T2_11.r.r T3_3.l.r T4_4.l.r T5_2.r.l suffix11418 = some suffix11419 := by decide +kernel

private theorem ok_root_3_4_2_b25_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.r.r.v).add T3_3.l.r.v).add T4_4.l.r.v).add T5_2.r.r.v) T1_6.r.r T2_11.r.r T3_3.l.r T4_4.l.r T5_2.r.r suffix11419 = some suffix11451 := by decide +kernel

private theorem ok_root_3_4_2_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_11.r.v).add T3_3.l.v).add T4_4.l.v).add T5_2.r.v) T1_6.r T2_11.r T3_3.l T4_4.l T5_2.r suffix11112 = some suffix11451 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_6.r T2_11.r T3_3.l T4_4.l T5_2.r suffix11113 = some suffix11451
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11248)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11177)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11173)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11147)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11114)
            · exact ok_root_3_4_2_b25_b0
            · exact ok_root_3_4_2_b25_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11148)
            · exact ok_root_3_4_2_b25_b2
            · exact ok_root_3_4_2_b25_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11175)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11174)
            · exact ok_root_3_4_2_b25_b4
            · exact ok_root_3_4_2_b25_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11176)
            · exact ok_root_3_4_2_b25_b6
            · exact ok_root_3_4_2_b25_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11244)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11211)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11178)
            · exact ok_root_3_4_2_b25_b8
            · exact ok_root_3_4_2_b25_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11212)
            · exact ok_root_3_4_2_b25_b10
            · exact ok_root_3_4_2_b25_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11246)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11245)
            · exact ok_root_3_4_2_b25_b12
            · exact ok_root_3_4_2_b25_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11247)
            · exact ok_root_3_4_2_b25_b14
            · exact ok_root_3_4_2_b25_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11316)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11312)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11282)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11249)
            · exact ok_root_3_4_2_b25_b16
            · exact ok_root_3_4_2_b25_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11283)
            · exact ok_root_3_4_2_b25_b18
            · exact ok_root_3_4_2_b25_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11314)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11313)
            · exact ok_root_3_4_2_b25_b20
            · exact ok_root_3_4_2_b25_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11315)
            · exact ok_root_3_4_2_b25_b22
            · exact ok_root_3_4_2_b25_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11384)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11350)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11317)
            · exact ok_root_3_4_2_b25_b24
            · exact ok_root_3_4_2_b25_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11351)
            · exact ok_root_3_4_2_b25_b26
            · exact ok_root_3_4_2_b25_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11418)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11385)
            · exact ok_root_3_4_2_b25_b28
            · exact ok_root_3_4_2_b25_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11419)
            · exact ok_root_3_4_2_b25_b30
            · exact ok_root_3_4_2_b25_b31

private theorem ok_root_3_4_2_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_11.r.v).add T3_3.l.v).add T4_4.r.v).add T5_2.l.v) T1_6.r T2_11.r T3_3.l T4_4.r T5_2.l suffix11451 = some suffix11451 := by decide +kernel

private theorem ok_root_3_4_2_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_11.r.v).add T3_3.l.v).add T4_4.r.v).add T5_2.r.v) T1_6.r T2_11.r T3_3.l T4_4.r T5_2.r suffix11451 = some suffix11461 := by decide +kernel

private theorem ok_root_3_4_2_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_11.r.v).add T3_3.r.v).add T4_4.l.v).add T5_2.l.v) T1_6.r T2_11.r T3_3.r T4_4.l T5_2.l suffix11461 = some suffix11462 := by decide +kernel

private theorem ok_root_3_4_2_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_11.r.v).add T3_3.r.v).add T4_4.l.v).add T5_2.r.v) T1_6.r T2_11.r T3_3.r T4_4.l T5_2.r suffix11462 = some suffix11473 := by decide +kernel

private theorem ok_root_3_4_2_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_11.r.v).add T3_3.r.v).add T4_4.r.v).add T5_2.l.v) T1_6.r T2_11.r T3_3.r T4_4.r T5_2.l suffix11473 = some suffix11473 := by decide +kernel

private theorem ok_root_3_4_2_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_11.r.v).add T3_3.r.v).add T4_4.r.v).add T5_2.r.v) T1_6.r T2_11.r T3_3.r T4_4.r T5_2.r suffix11473 = some suffix11476 := by decide +kernel

private theorem ok_root_3_4_2 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_6.v).add T2_11.v).add T3_3.v).add T4_4.v).add T5_2.v) T1_6 T2_11 T3_3 T4_4 T5_2 suffix11077 = some suffix11476 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_6 T2_11 T3_3 T4_4 T5_2 suffix11078 = some suffix11476
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11099)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11080)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11080)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11079)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11078)
            · exact ok_root_3_4_2_b0
            · exact ok_root_3_4_2_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11079)
            · exact ok_root_3_4_2_b2
            · exact ok_root_3_4_2_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11080)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11080)
            · exact ok_root_3_4_2_b4
            · exact ok_root_3_4_2_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11080)
            · exact ok_root_3_4_2_b6
            · exact ok_root_3_4_2_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11097)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11096)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11081)
            · exact ok_root_3_4_2_b8
            · exact ok_root_3_4_2_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11096)
            · exact ok_root_3_4_2_b10
            · exact ok_root_3_4_2_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11098)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11097)
            · exact ok_root_3_4_2_b12
            · exact ok_root_3_4_2_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11098)
            · exact ok_root_3_4_2_b14
            · exact ok_root_3_4_2_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11111)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11110)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11109)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11099)
            · exact ok_root_3_4_2_b16
            · exact ok_root_3_4_2_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11109)
            · exact ok_root_3_4_2_b18
            · exact ok_root_3_4_2_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11111)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11110)
            · exact ok_root_3_4_2_b20
            · exact ok_root_3_4_2_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11111)
            · exact ok_root_3_4_2_b22
            · exact ok_root_3_4_2_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11461)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11451)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11112)
            · exact ok_root_3_4_2_b24
            · exact ok_root_3_4_2_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11451)
            · exact ok_root_3_4_2_b26
            · exact ok_root_3_4_2_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11473)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11462)
            · exact ok_root_3_4_2_b28
            · exact ok_root_3_4_2_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11473)
            · exact ok_root_3_4_2_b30
            · exact ok_root_3_4_2_b31

private theorem ok_root_3_4_3_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_11.l.v).add T3_3.l.v).add T4_4.l.v).add T5_3.l.v) T1_6.l T2_11.l T3_3.l T4_4.l T5_3.l suffix11477 = some suffix11488 := by decide +kernel

private theorem ok_root_3_4_3_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_11.l.v).add T3_3.l.v).add T4_4.l.v).add T5_3.r.v) T1_6.l T2_11.l T3_3.l T4_4.l T5_3.r suffix11488 = some suffix11490 := by decide +kernel

private theorem ok_root_3_4_3_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_11.l.v).add T3_3.l.v).add T4_4.r.v).add T5_3.l.v) T1_6.l T2_11.l T3_3.l T4_4.r T5_3.l suffix11490 = some suffix11491 := by decide +kernel

private theorem ok_root_3_4_3_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_11.l.v).add T3_3.l.v).add T4_4.r.v).add T5_3.r.v) T1_6.l T2_11.l T3_3.l T4_4.r T5_3.r suffix11491 = some suffix11492 := by decide +kernel

private theorem ok_root_3_4_3_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_11.l.v).add T3_3.r.v).add T4_4.l.v).add T5_3.l.v) T1_6.l T2_11.l T3_3.r T4_4.l T5_3.l suffix11492 = some suffix11493 := by decide +kernel

private theorem ok_root_3_4_3_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_11.l.v).add T3_3.r.v).add T4_4.l.v).add T5_3.r.v) T1_6.l T2_11.l T3_3.r T4_4.l T5_3.r suffix11493 = some suffix11493 := by decide +kernel

private theorem ok_root_3_4_3_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_11.l.v).add T3_3.r.v).add T4_4.r.v).add T5_3.l.v) T1_6.l T2_11.l T3_3.r T4_4.r T5_3.l suffix11493 = some suffix11494 := by decide +kernel

private theorem ok_root_3_4_3_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_11.l.v).add T3_3.r.v).add T4_4.r.v).add T5_3.r.v) T1_6.l T2_11.l T3_3.r T4_4.r T5_3.r suffix11494 = some suffix11495 := by decide +kernel

private theorem ok_root_3_4_3_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_11.r.v).add T3_3.l.v).add T4_4.l.v).add T5_3.l.v) T1_6.l T2_11.r T3_3.l T4_4.l T5_3.l suffix11495 = some suffix11517 := by decide +kernel

private theorem ok_root_3_4_3_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_11.r.v).add T3_3.l.v).add T4_4.l.v).add T5_3.r.v) T1_6.l T2_11.r T3_3.l T4_4.l T5_3.r suffix11517 = some suffix11524 := by decide +kernel

private theorem ok_root_3_4_3_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_11.r.v).add T3_3.l.v).add T4_4.r.v).add T5_3.l.v) T1_6.l T2_11.r T3_3.l T4_4.r T5_3.l suffix11524 = some suffix11533 := by decide +kernel

private theorem ok_root_3_4_3_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_11.r.v).add T3_3.l.v).add T4_4.r.v).add T5_3.r.v) T1_6.l T2_11.r T3_3.l T4_4.r T5_3.r suffix11533 = some suffix11534 := by decide +kernel

private theorem ok_root_3_4_3_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_11.r.v).add T3_3.r.v).add T4_4.l.v).add T5_3.l.v) T1_6.l T2_11.r T3_3.r T4_4.l T5_3.l suffix11534 = some suffix11535 := by decide +kernel

private theorem ok_root_3_4_3_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_11.r.v).add T3_3.r.v).add T4_4.l.v).add T5_3.r.v) T1_6.l T2_11.r T3_3.r T4_4.l T5_3.r suffix11535 = some suffix11536 := by decide +kernel

private theorem ok_root_3_4_3_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_11.r.v).add T3_3.r.v).add T4_4.r.v).add T5_3.l.v) T1_6.l T2_11.r T3_3.r T4_4.r T5_3.l suffix11536 = some suffix11537 := by decide +kernel

private theorem ok_root_3_4_3_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_11.r.v).add T3_3.r.v).add T4_4.r.v).add T5_3.r.v) T1_6.l T2_11.r T3_3.r T4_4.r T5_3.r suffix11537 = some suffix11538 := by decide +kernel

private theorem ok_root_3_4_3_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_11.l.v).add T3_3.l.v).add T4_4.l.v).add T5_3.l.v) T1_6.r T2_11.l T3_3.l T4_4.l T5_3.l suffix11538 = some suffix11556 := by decide +kernel

private theorem ok_root_3_4_3_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_11.l.v).add T3_3.l.v).add T4_4.l.v).add T5_3.r.v) T1_6.r T2_11.l T3_3.l T4_4.l T5_3.r suffix11556 = some suffix11561 := by decide +kernel

private theorem ok_root_3_4_3_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_11.l.v).add T3_3.l.v).add T4_4.r.v).add T5_3.l.v) T1_6.r T2_11.l T3_3.l T4_4.r T5_3.l suffix11561 = some suffix11567 := by decide +kernel

private theorem ok_root_3_4_3_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_11.l.v).add T3_3.l.v).add T4_4.r.v).add T5_3.r.v) T1_6.r T2_11.l T3_3.l T4_4.r T5_3.r suffix11567 = some suffix11568 := by decide +kernel

private theorem ok_root_3_4_3_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_11.l.v).add T3_3.r.v).add T4_4.l.v).add T5_3.l.v) T1_6.r T2_11.l T3_3.r T4_4.l T5_3.l suffix11568 = some suffix11569 := by decide +kernel

private theorem ok_root_3_4_3_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_11.l.v).add T3_3.r.v).add T4_4.l.v).add T5_3.r.v) T1_6.r T2_11.l T3_3.r T4_4.l T5_3.r suffix11569 = some suffix11569 := by decide +kernel

private theorem ok_root_3_4_3_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_11.l.v).add T3_3.r.v).add T4_4.r.v).add T5_3.l.v) T1_6.r T2_11.l T3_3.r T4_4.r T5_3.l suffix11569 = some suffix11570 := by decide +kernel

private theorem ok_root_3_4_3_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_11.l.v).add T3_3.r.v).add T4_4.r.v).add T5_3.r.v) T1_6.r T2_11.l T3_3.r T4_4.r T5_3.r suffix11570 = some suffix11571 := by decide +kernel

private theorem ok_root_3_4_3_b24_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.r.l.v).add T3_3.l.l.v).add T4_4.l.l.v).add T5_3.l.l.v) T1_6.r.l T2_11.r.l T3_3.l.l T4_4.l.l T5_3.l.l suffix11572 = some suffix11605 := by decide +kernel

private theorem ok_root_3_4_3_b24_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.r.l.v).add T3_3.l.l.v).add T4_4.l.l.v).add T5_3.l.r.v) T1_6.r.l T2_11.r.l T3_3.l.l T4_4.l.l T5_3.l.r suffix11605 = some suffix11637 := by decide +kernel

private theorem ok_root_3_4_3_b24_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.r.l.v).add T3_3.l.l.v).add T4_4.l.r.v).add T5_3.l.l.v) T1_6.r.l T2_11.r.l T3_3.l.l T4_4.l.r T5_3.l.l suffix11637 = some suffix11670 := by decide +kernel

private theorem ok_root_3_4_3_b24_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.r.l.v).add T3_3.l.l.v).add T4_4.l.r.v).add T5_3.l.r.v) T1_6.r.l T2_11.r.l T3_3.l.l T4_4.l.r T5_3.l.r suffix11670 = some suffix11703 := by decide +kernel

private theorem ok_root_3_4_3_b24_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.r.l.v).add T3_3.l.r.v).add T4_4.l.l.v).add T5_3.l.l.v) T1_6.r.l T2_11.r.l T3_3.l.r T4_4.l.l T5_3.l.l suffix11703 = some suffix11704 := by decide +kernel

private theorem ok_root_3_4_3_b24_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.r.l.v).add T3_3.l.r.v).add T4_4.l.l.v).add T5_3.l.r.v) T1_6.r.l T2_11.r.l T3_3.l.r T4_4.l.l T5_3.l.r suffix11704 = some suffix11705 := by decide +kernel

private theorem ok_root_3_4_3_b24_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.r.l.v).add T3_3.l.r.v).add T4_4.l.r.v).add T5_3.l.l.v) T1_6.r.l T2_11.r.l T3_3.l.r T4_4.l.r T5_3.l.l suffix11705 = some suffix11706 := by decide +kernel

private theorem ok_root_3_4_3_b24_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.r.l.v).add T3_3.l.r.v).add T4_4.l.r.v).add T5_3.l.r.v) T1_6.r.l T2_11.r.l T3_3.l.r T4_4.l.r T5_3.l.r suffix11706 = some suffix11727 := by decide +kernel

private theorem ok_root_3_4_3_b24_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.r.r.v).add T3_3.l.l.v).add T4_4.l.l.v).add T5_3.l.l.v) T1_6.r.l T2_11.r.r T3_3.l.l T4_4.l.l T5_3.l.l suffix11727 = some suffix11760 := by decide +kernel

private theorem ok_root_3_4_3_b24_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.r.r.v).add T3_3.l.l.v).add T4_4.l.l.v).add T5_3.l.r.v) T1_6.r.l T2_11.r.r T3_3.l.l T4_4.l.l T5_3.l.r suffix11760 = some suffix11793 := by decide +kernel

private theorem ok_root_3_4_3_b24_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.r.r.v).add T3_3.l.l.v).add T4_4.l.r.v).add T5_3.l.l.v) T1_6.r.l T2_11.r.r T3_3.l.l T4_4.l.r T5_3.l.l suffix11793 = some suffix11826 := by decide +kernel

private theorem ok_root_3_4_3_b24_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.r.r.v).add T3_3.l.l.v).add T4_4.l.r.v).add T5_3.l.r.v) T1_6.r.l T2_11.r.r T3_3.l.l T4_4.l.r T5_3.l.r suffix11826 = some suffix11859 := by decide +kernel

private theorem ok_root_3_4_3_b24_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.r.r.v).add T3_3.l.r.v).add T4_4.l.l.v).add T5_3.l.l.v) T1_6.r.l T2_11.r.r T3_3.l.r T4_4.l.l T5_3.l.l suffix11859 = some suffix11892 := by decide +kernel

private theorem ok_root_3_4_3_b24_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.r.r.v).add T3_3.l.r.v).add T4_4.l.l.v).add T5_3.l.r.v) T1_6.r.l T2_11.r.r T3_3.l.r T4_4.l.l T5_3.l.r suffix11892 = some suffix11913 := by decide +kernel

private theorem ok_root_3_4_3_b24_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.r.r.v).add T3_3.l.r.v).add T4_4.l.r.v).add T5_3.l.l.v) T1_6.r.l T2_11.r.r T3_3.l.r T4_4.l.r T5_3.l.l suffix11913 = some suffix11946 := by decide +kernel

private theorem ok_root_3_4_3_b24_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.r.r.v).add T3_3.l.r.v).add T4_4.l.r.v).add T5_3.l.r.v) T1_6.r.l T2_11.r.r T3_3.l.r T4_4.l.r T5_3.l.r suffix11946 = some suffix11977 := by decide +kernel

private theorem ok_root_3_4_3_b24_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.r.l.v).add T3_3.l.l.v).add T4_4.l.l.v).add T5_3.l.l.v) T1_6.r.r T2_11.r.l T3_3.l.l T4_4.l.l T5_3.l.l suffix11977 = some suffix12010 := by decide +kernel

private theorem ok_root_3_4_3_b24_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.r.l.v).add T3_3.l.l.v).add T4_4.l.l.v).add T5_3.l.r.v) T1_6.r.r T2_11.r.l T3_3.l.l T4_4.l.l T5_3.l.r suffix12010 = some suffix12043 := by decide +kernel

private theorem ok_root_3_4_3_b24_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.r.l.v).add T3_3.l.l.v).add T4_4.l.r.v).add T5_3.l.l.v) T1_6.r.r T2_11.r.l T3_3.l.l T4_4.l.r T5_3.l.l suffix12043 = some suffix12076 := by decide +kernel

private theorem ok_root_3_4_3_b24_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.r.l.v).add T3_3.l.l.v).add T4_4.l.r.v).add T5_3.l.r.v) T1_6.r.r T2_11.r.l T3_3.l.l T4_4.l.r T5_3.l.r suffix12076 = some suffix12109 := by decide +kernel

private theorem ok_root_3_4_3_b24_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.r.l.v).add T3_3.l.r.v).add T4_4.l.l.v).add T5_3.l.l.v) T1_6.r.r T2_11.r.l T3_3.l.r T4_4.l.l T5_3.l.l suffix12109 = some suffix12110 := by decide +kernel

private theorem ok_root_3_4_3_b24_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.r.l.v).add T3_3.l.r.v).add T4_4.l.l.v).add T5_3.l.r.v) T1_6.r.r T2_11.r.l T3_3.l.r T4_4.l.l T5_3.l.r suffix12110 = some suffix12111 := by decide +kernel

private theorem ok_root_3_4_3_b24_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.r.l.v).add T3_3.l.r.v).add T4_4.l.r.v).add T5_3.l.l.v) T1_6.r.r T2_11.r.l T3_3.l.r T4_4.l.r T5_3.l.l suffix12111 = some suffix12112 := by decide +kernel

private theorem ok_root_3_4_3_b24_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.r.l.v).add T3_3.l.r.v).add T4_4.l.r.v).add T5_3.l.r.v) T1_6.r.r T2_11.r.l T3_3.l.r T4_4.l.r T5_3.l.r suffix12112 = some suffix12135 := by decide +kernel

private theorem ok_root_3_4_3_b24_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.r.r.v).add T3_3.l.l.v).add T4_4.l.l.v).add T5_3.l.l.v) T1_6.r.r T2_11.r.r T3_3.l.l T4_4.l.l T5_3.l.l suffix12135 = some suffix12168 := by decide +kernel

private theorem ok_root_3_4_3_b24_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.r.r.v).add T3_3.l.l.v).add T4_4.l.l.v).add T5_3.l.r.v) T1_6.r.r T2_11.r.r T3_3.l.l T4_4.l.l T5_3.l.r suffix12168 = some suffix12201 := by decide +kernel

private theorem ok_root_3_4_3_b24_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.r.r.v).add T3_3.l.l.v).add T4_4.l.r.v).add T5_3.l.l.v) T1_6.r.r T2_11.r.r T3_3.l.l T4_4.l.r T5_3.l.l suffix12201 = some suffix12234 := by decide +kernel

private theorem ok_root_3_4_3_b24_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.r.r.v).add T3_3.l.l.v).add T4_4.l.r.v).add T5_3.l.r.v) T1_6.r.r T2_11.r.r T3_3.l.l T4_4.l.r T5_3.l.r suffix12234 = some suffix12267 := by decide +kernel

private theorem ok_root_3_4_3_b24_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.r.r.v).add T3_3.l.r.v).add T4_4.l.l.v).add T5_3.l.l.v) T1_6.r.r T2_11.r.r T3_3.l.r T4_4.l.l T5_3.l.l suffix12267 = some suffix12300 := by decide +kernel

private theorem ok_root_3_4_3_b24_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.r.r.v).add T3_3.l.r.v).add T4_4.l.l.v).add T5_3.l.r.v) T1_6.r.r T2_11.r.r T3_3.l.r T4_4.l.l T5_3.l.r suffix12300 = some suffix12331 := by decide +kernel

private theorem ok_root_3_4_3_b24_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.r.r.v).add T3_3.l.r.v).add T4_4.l.r.v).add T5_3.l.l.v) T1_6.r.r T2_11.r.r T3_3.l.r T4_4.l.r T5_3.l.l suffix12331 = some suffix12364 := by decide +kernel

private theorem ok_root_3_4_3_b24_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.r.r.v).add T3_3.l.r.v).add T4_4.l.r.v).add T5_3.l.r.v) T1_6.r.r T2_11.r.r T3_3.l.r T4_4.l.r T5_3.l.r suffix12364 = some suffix12397 := by decide +kernel

private theorem ok_root_3_4_3_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_11.r.v).add T3_3.l.v).add T4_4.l.v).add T5_3.l.v) T1_6.r T2_11.r T3_3.l T4_4.l T5_3.l suffix11571 = some suffix12397 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_6.r T2_11.r T3_3.l T4_4.l T5_3.l suffix11572 = some suffix12397
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11977)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11727)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11703)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11637)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11605)
            · exact ok_root_3_4_3_b24_b0
            · exact ok_root_3_4_3_b24_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11670)
            · exact ok_root_3_4_3_b24_b2
            · exact ok_root_3_4_3_b24_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11705)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11704)
            · exact ok_root_3_4_3_b24_b4
            · exact ok_root_3_4_3_b24_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11706)
            · exact ok_root_3_4_3_b24_b6
            · exact ok_root_3_4_3_b24_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11859)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11793)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11760)
            · exact ok_root_3_4_3_b24_b8
            · exact ok_root_3_4_3_b24_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11826)
            · exact ok_root_3_4_3_b24_b10
            · exact ok_root_3_4_3_b24_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11913)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11892)
            · exact ok_root_3_4_3_b24_b12
            · exact ok_root_3_4_3_b24_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11946)
            · exact ok_root_3_4_3_b24_b14
            · exact ok_root_3_4_3_b24_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12135)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12109)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12043)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12010)
            · exact ok_root_3_4_3_b24_b16
            · exact ok_root_3_4_3_b24_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12076)
            · exact ok_root_3_4_3_b24_b18
            · exact ok_root_3_4_3_b24_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12111)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12110)
            · exact ok_root_3_4_3_b24_b20
            · exact ok_root_3_4_3_b24_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12112)
            · exact ok_root_3_4_3_b24_b22
            · exact ok_root_3_4_3_b24_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12267)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12201)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12168)
            · exact ok_root_3_4_3_b24_b24
            · exact ok_root_3_4_3_b24_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12234)
            · exact ok_root_3_4_3_b24_b26
            · exact ok_root_3_4_3_b24_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12331)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12300)
            · exact ok_root_3_4_3_b24_b28
            · exact ok_root_3_4_3_b24_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12364)
            · exact ok_root_3_4_3_b24_b30
            · exact ok_root_3_4_3_b24_b31

private theorem ok_root_3_4_3_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_11.r.v).add T3_3.l.v).add T4_4.l.v).add T5_3.r.v) T1_6.r T2_11.r T3_3.l T4_4.l T5_3.r suffix12397 = some suffix12606 := by decide +kernel

private theorem ok_root_3_4_3_b26_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.r.l.v).add T3_3.l.l.v).add T4_4.r.l.v).add T5_3.l.l.v) T1_6.r.l T2_11.r.l T3_3.l.l T4_4.r.l T5_3.l.l suffix12607 = some suffix12621 := by decide +kernel

private theorem ok_root_3_4_3_b26_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.r.l.v).add T3_3.l.l.v).add T4_4.r.l.v).add T5_3.l.r.v) T1_6.r.l T2_11.r.l T3_3.l.l T4_4.r.l T5_3.l.r suffix12621 = some suffix12640 := by decide +kernel

private theorem ok_root_3_4_3_b26_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.r.l.v).add T3_3.l.l.v).add T4_4.r.r.v).add T5_3.l.l.v) T1_6.r.l T2_11.r.l T3_3.l.l T4_4.r.r T5_3.l.l suffix12640 = some suffix12640 := by decide +kernel

private theorem ok_root_3_4_3_b26_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.r.l.v).add T3_3.l.l.v).add T4_4.r.r.v).add T5_3.l.r.v) T1_6.r.l T2_11.r.l T3_3.l.l T4_4.r.r T5_3.l.r suffix12640 = some suffix12641 := by decide +kernel

private theorem ok_root_3_4_3_b26_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.r.l.v).add T3_3.l.r.v).add T4_4.r.l.v).add T5_3.l.l.v) T1_6.r.l T2_11.r.l T3_3.l.r T4_4.r.l T5_3.l.l suffix12641 = some suffix12642 := by decide +kernel

private theorem ok_root_3_4_3_b26_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.r.l.v).add T3_3.l.r.v).add T4_4.r.l.v).add T5_3.l.r.v) T1_6.r.l T2_11.r.l T3_3.l.r T4_4.r.l T5_3.l.r suffix12642 = some suffix12643 := by decide +kernel

private theorem ok_root_3_4_3_b26_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.r.l.v).add T3_3.l.r.v).add T4_4.r.r.v).add T5_3.l.l.v) T1_6.r.l T2_11.r.l T3_3.l.r T4_4.r.r T5_3.l.l suffix12643 = some suffix12643 := by decide +kernel

private theorem ok_root_3_4_3_b26_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.r.l.v).add T3_3.l.r.v).add T4_4.r.r.v).add T5_3.l.r.v) T1_6.r.l T2_11.r.l T3_3.l.r T4_4.r.r T5_3.l.r suffix12643 = some suffix12644 := by decide +kernel

private theorem ok_root_3_4_3_b26_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.r.r.v).add T3_3.l.l.v).add T4_4.r.l.v).add T5_3.l.l.v) T1_6.r.l T2_11.r.r T3_3.l.l T4_4.r.l T5_3.l.l suffix12644 = some suffix12667 := by decide +kernel

private theorem ok_root_3_4_3_b26_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.r.r.v).add T3_3.l.l.v).add T4_4.r.l.v).add T5_3.l.r.v) T1_6.r.l T2_11.r.r T3_3.l.l T4_4.r.l T5_3.l.r suffix12667 = some suffix12694 := by decide +kernel

private theorem ok_root_3_4_3_b26_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.r.r.v).add T3_3.l.l.v).add T4_4.r.r.v).add T5_3.l.l.v) T1_6.r.l T2_11.r.r T3_3.l.l T4_4.r.r T5_3.l.l suffix12694 = some suffix12695 := by decide +kernel

private theorem ok_root_3_4_3_b26_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.r.r.v).add T3_3.l.l.v).add T4_4.r.r.v).add T5_3.l.r.v) T1_6.r.l T2_11.r.r T3_3.l.l T4_4.r.r T5_3.l.r suffix12695 = some suffix12696 := by decide +kernel

private theorem ok_root_3_4_3_b26_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.r.r.v).add T3_3.l.r.v).add T4_4.r.l.v).add T5_3.l.l.v) T1_6.r.l T2_11.r.r T3_3.l.r T4_4.r.l T5_3.l.l suffix12696 = some suffix12718 := by decide +kernel

private theorem ok_root_3_4_3_b26_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.r.r.v).add T3_3.l.r.v).add T4_4.r.l.v).add T5_3.l.r.v) T1_6.r.l T2_11.r.r T3_3.l.r T4_4.r.l T5_3.l.r suffix12718 = some suffix12748 := by decide +kernel

private theorem ok_root_3_4_3_b26_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.r.r.v).add T3_3.l.r.v).add T4_4.r.r.v).add T5_3.l.l.v) T1_6.r.l T2_11.r.r T3_3.l.r T4_4.r.r T5_3.l.l suffix12748 = some suffix12749 := by decide +kernel

private theorem ok_root_3_4_3_b26_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_11.r.r.v).add T3_3.l.r.v).add T4_4.r.r.v).add T5_3.l.r.v) T1_6.r.l T2_11.r.r T3_3.l.r T4_4.r.r T5_3.l.r suffix12749 = some suffix12750 := by decide +kernel

private theorem ok_root_3_4_3_b26_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.r.l.v).add T3_3.l.l.v).add T4_4.r.l.v).add T5_3.l.l.v) T1_6.r.r T2_11.r.l T3_3.l.l T4_4.r.l T5_3.l.l suffix12750 = some suffix12769 := by decide +kernel

private theorem ok_root_3_4_3_b26_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.r.l.v).add T3_3.l.l.v).add T4_4.r.l.v).add T5_3.l.r.v) T1_6.r.r T2_11.r.l T3_3.l.l T4_4.r.l T5_3.l.r suffix12769 = some suffix12789 := by decide +kernel

private theorem ok_root_3_4_3_b26_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.r.l.v).add T3_3.l.l.v).add T4_4.r.r.v).add T5_3.l.l.v) T1_6.r.r T2_11.r.l T3_3.l.l T4_4.r.r T5_3.l.l suffix12789 = some suffix12790 := by decide +kernel

private theorem ok_root_3_4_3_b26_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.r.l.v).add T3_3.l.l.v).add T4_4.r.r.v).add T5_3.l.r.v) T1_6.r.r T2_11.r.l T3_3.l.l T4_4.r.r T5_3.l.r suffix12790 = some suffix12791 := by decide +kernel

private theorem ok_root_3_4_3_b26_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.r.l.v).add T3_3.l.r.v).add T4_4.r.l.v).add T5_3.l.l.v) T1_6.r.r T2_11.r.l T3_3.l.r T4_4.r.l T5_3.l.l suffix12791 = some suffix12792 := by decide +kernel

private theorem ok_root_3_4_3_b26_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.r.l.v).add T3_3.l.r.v).add T4_4.r.l.v).add T5_3.l.r.v) T1_6.r.r T2_11.r.l T3_3.l.r T4_4.r.l T5_3.l.r suffix12792 = some suffix12793 := by decide +kernel

private theorem ok_root_3_4_3_b26_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.r.l.v).add T3_3.l.r.v).add T4_4.r.r.v).add T5_3.l.l.v) T1_6.r.r T2_11.r.l T3_3.l.r T4_4.r.r T5_3.l.l suffix12793 = some suffix12793 := by decide +kernel

private theorem ok_root_3_4_3_b26_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.r.l.v).add T3_3.l.r.v).add T4_4.r.r.v).add T5_3.l.r.v) T1_6.r.r T2_11.r.l T3_3.l.r T4_4.r.r T5_3.l.r suffix12793 = some suffix12794 := by decide +kernel

private theorem ok_root_3_4_3_b26_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.r.r.v).add T3_3.l.l.v).add T4_4.r.l.v).add T5_3.l.l.v) T1_6.r.r T2_11.r.r T3_3.l.l T4_4.r.l T5_3.l.l suffix12794 = some suffix12827 := by decide +kernel

private theorem ok_root_3_4_3_b26_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.r.r.v).add T3_3.l.l.v).add T4_4.r.l.v).add T5_3.l.r.v) T1_6.r.r T2_11.r.r T3_3.l.l T4_4.r.l T5_3.l.r suffix12827 = some suffix12860 := by decide +kernel

private theorem ok_root_3_4_3_b26_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.r.r.v).add T3_3.l.l.v).add T4_4.r.r.v).add T5_3.l.l.v) T1_6.r.r T2_11.r.r T3_3.l.l T4_4.r.r T5_3.l.l suffix12860 = some suffix12861 := by decide +kernel

private theorem ok_root_3_4_3_b26_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.r.r.v).add T3_3.l.l.v).add T4_4.r.r.v).add T5_3.l.r.v) T1_6.r.r T2_11.r.r T3_3.l.l T4_4.r.r T5_3.l.r suffix12861 = some suffix12862 := by decide +kernel

private theorem ok_root_3_4_3_b26_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.r.r.v).add T3_3.l.r.v).add T4_4.r.l.v).add T5_3.l.l.v) T1_6.r.r T2_11.r.r T3_3.l.r T4_4.r.l T5_3.l.l suffix12862 = some suffix12893 := by decide +kernel

private theorem ok_root_3_4_3_b26_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.r.r.v).add T3_3.l.r.v).add T4_4.r.l.v).add T5_3.l.r.v) T1_6.r.r T2_11.r.r T3_3.l.r T4_4.r.l T5_3.l.r suffix12893 = some suffix12926 := by decide +kernel

private theorem ok_root_3_4_3_b26_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.r.r.v).add T3_3.l.r.v).add T4_4.r.r.v).add T5_3.l.l.v) T1_6.r.r T2_11.r.r T3_3.l.r T4_4.r.r T5_3.l.l suffix12926 = some suffix12927 := by decide +kernel

private theorem ok_root_3_4_3_b26_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_11.r.r.v).add T3_3.l.r.v).add T4_4.r.r.v).add T5_3.l.r.v) T1_6.r.r T2_11.r.r T3_3.l.r T4_4.r.r T5_3.l.r suffix12927 = some suffix12928 := by decide +kernel

private theorem ok_root_3_4_3_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_11.r.v).add T3_3.l.v).add T4_4.r.v).add T5_3.l.v) T1_6.r T2_11.r T3_3.l T4_4.r T5_3.l suffix12606 = some suffix12928 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_6.r T2_11.r T3_3.l T4_4.r T5_3.l suffix12607 = some suffix12928
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12750)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12644)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12641)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12640)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12621)
            · exact ok_root_3_4_3_b26_b0
            · exact ok_root_3_4_3_b26_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12640)
            · exact ok_root_3_4_3_b26_b2
            · exact ok_root_3_4_3_b26_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12643)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12642)
            · exact ok_root_3_4_3_b26_b4
            · exact ok_root_3_4_3_b26_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12643)
            · exact ok_root_3_4_3_b26_b6
            · exact ok_root_3_4_3_b26_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12696)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12694)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12667)
            · exact ok_root_3_4_3_b26_b8
            · exact ok_root_3_4_3_b26_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12695)
            · exact ok_root_3_4_3_b26_b10
            · exact ok_root_3_4_3_b26_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12748)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12718)
            · exact ok_root_3_4_3_b26_b12
            · exact ok_root_3_4_3_b26_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12749)
            · exact ok_root_3_4_3_b26_b14
            · exact ok_root_3_4_3_b26_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12794)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12791)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12789)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12769)
            · exact ok_root_3_4_3_b26_b16
            · exact ok_root_3_4_3_b26_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12790)
            · exact ok_root_3_4_3_b26_b18
            · exact ok_root_3_4_3_b26_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12793)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12792)
            · exact ok_root_3_4_3_b26_b20
            · exact ok_root_3_4_3_b26_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12793)
            · exact ok_root_3_4_3_b26_b22
            · exact ok_root_3_4_3_b26_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12862)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12860)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12827)
            · exact ok_root_3_4_3_b26_b24
            · exact ok_root_3_4_3_b26_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12861)
            · exact ok_root_3_4_3_b26_b26
            · exact ok_root_3_4_3_b26_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12926)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12893)
            · exact ok_root_3_4_3_b26_b28
            · exact ok_root_3_4_3_b26_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12927)
            · exact ok_root_3_4_3_b26_b30
            · exact ok_root_3_4_3_b26_b31

private theorem ok_root_3_4_3_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_11.r.v).add T3_3.l.v).add T4_4.r.v).add T5_3.r.v) T1_6.r T2_11.r T3_3.l T4_4.r T5_3.r suffix12928 = some suffix13034 := by decide +kernel

private theorem ok_root_3_4_3_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_11.r.v).add T3_3.r.v).add T4_4.l.v).add T5_3.l.v) T1_6.r T2_11.r T3_3.r T4_4.l T5_3.l suffix13034 = some suffix13103 := by decide +kernel

private theorem ok_root_3_4_3_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_11.r.v).add T3_3.r.v).add T4_4.l.v).add T5_3.r.v) T1_6.r T2_11.r T3_3.r T4_4.l T5_3.r suffix13103 = some suffix13108 := by decide +kernel

private theorem ok_root_3_4_3_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_11.r.v).add T3_3.r.v).add T4_4.r.v).add T5_3.l.v) T1_6.r T2_11.r T3_3.r T4_4.r T5_3.l suffix13108 = some suffix13149 := by decide +kernel

private theorem ok_root_3_4_3_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_11.r.v).add T3_3.r.v).add T4_4.r.v).add T5_3.r.v) T1_6.r T2_11.r T3_3.r T4_4.r T5_3.r suffix13149 = some suffix13160 := by decide +kernel

private theorem ok_root_3_4_3 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_6.v).add T2_11.v).add T3_3.v).add T4_4.v).add T5_3.v) T1_6 T2_11 T3_3 T4_4 T5_3 suffix11476 = some suffix13160 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_6 T2_11 T3_3 T4_4 T5_3 suffix11477 = some suffix13160
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11538)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11495)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11492)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11490)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11488)
            · exact ok_root_3_4_3_b0
            · exact ok_root_3_4_3_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11491)
            · exact ok_root_3_4_3_b2
            · exact ok_root_3_4_3_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11493)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11493)
            · exact ok_root_3_4_3_b4
            · exact ok_root_3_4_3_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11494)
            · exact ok_root_3_4_3_b6
            · exact ok_root_3_4_3_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11534)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11524)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11517)
            · exact ok_root_3_4_3_b8
            · exact ok_root_3_4_3_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11533)
            · exact ok_root_3_4_3_b10
            · exact ok_root_3_4_3_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11536)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11535)
            · exact ok_root_3_4_3_b12
            · exact ok_root_3_4_3_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11537)
            · exact ok_root_3_4_3_b14
            · exact ok_root_3_4_3_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11571)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11568)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11561)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11556)
            · exact ok_root_3_4_3_b16
            · exact ok_root_3_4_3_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11567)
            · exact ok_root_3_4_3_b18
            · exact ok_root_3_4_3_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11569)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11569)
            · exact ok_root_3_4_3_b20
            · exact ok_root_3_4_3_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11570)
            · exact ok_root_3_4_3_b22
            · exact ok_root_3_4_3_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13034)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12606)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12397)
            · exact ok_root_3_4_3_b24
            · exact ok_root_3_4_3_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12928)
            · exact ok_root_3_4_3_b26
            · exact ok_root_3_4_3_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13108)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13103)
            · exact ok_root_3_4_3_b28
            · exact ok_root_3_4_3_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13149)
            · exact ok_root_3_4_3_b30
            · exact ok_root_3_4_3_b31

private theorem ok_root_3_4_4 : run_root_3_4 T5_4 suffix13160 = some suffix13166 := by decide +kernel

private theorem ok_root_3_4_5 : run_root_3_4 T5_5 suffix13166 = some suffix13166 := by decide +kernel

private theorem ok_root_3_4_6 : run_root_3_4 T5_6 suffix13166 = some suffix13166 := by decide +kernel

private theorem ok_root_3_4_7 : run_root_3_4 T5_7 suffix13166 = some suffix13166 := by decide +kernel

private theorem ok_root_3_4_8 : run_root_3_4 T5_8 suffix13166 = some suffix13166 := by decide +kernel

private theorem ok_root_3_4_9 : run_root_3_4 T5_9 suffix13166 = some suffix13166 := by decide +kernel

private theorem ok_root_3_4_10 : run_root_3_4 T5_10 suffix13166 = some suffix13166 := by decide +kernel

private theorem ok_root_3_4_11 : run_root_3_4 T5_11 suffix13166 = some suffix13166 := by decide +kernel

private theorem ok_root_3_4 : run_root_3 T4_4 suffix11076 = some suffix13166 := by
  have h12 : allH [] run_root_3_4 suffix13166 = some suffix13166 := rfl
  have h11 := prepend (f := run_root_3_4) ok_root_3_4_11 h12
  have h10 := prepend (f := run_root_3_4) ok_root_3_4_10 h11
  have h9 := prepend (f := run_root_3_4) ok_root_3_4_9 h10
  have h8 := prepend (f := run_root_3_4) ok_root_3_4_8 h9
  have h7 := prepend (f := run_root_3_4) ok_root_3_4_7 h8
  have h6 := prepend (f := run_root_3_4) ok_root_3_4_6 h7
  have h5 := prepend (f := run_root_3_4) ok_root_3_4_5 h6
  have h4 := prepend (f := run_root_3_4) ok_root_3_4_4 h5
  have h3 := prepend (f := run_root_3_4) ok_root_3_4_3 h4
  have h2 := prepend (f := run_root_3_4) ok_root_3_4_2 h3
  have h1 := prepend (f := run_root_3_4) ok_root_3_4_1 h2
  have h0 := prepend (f := run_root_3_4) ok_root_3_4_0 h1
  exact h0

private theorem ok_root_3_5 : run_root_3 T4_5 suffix13166 = some suffix13179 := by decide +kernel

private theorem ok_root_3_6 : run_root_3 T4_6 suffix13179 = some suffix13179 := by decide +kernel

private theorem ok_root_3_7 : run_root_3 T4_7 suffix13179 = some suffix13179 := by decide +kernel

private theorem ok_root_3_8 : run_root_3 T4_8 suffix13179 = some suffix13179 := by decide +kernel

private theorem ok_root_3_9 : run_root_3 T4_9 suffix13179 = some suffix13179 := by decide +kernel

private theorem ok_root_3_10 : run_root_3 T4_10 suffix13179 = some suffix13179 := by decide +kernel

private theorem ok_root_3_11 : run_root_3 T4_11 suffix13179 = some suffix13179 := by decide +kernel

private theorem ok_root_3 : run_root T3_3 suffix10442 = some suffix13179 := by
  have h12 : allH [] run_root_3 suffix13179 = some suffix13179 := rfl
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

private theorem ok_root_4 : run_root T3_4 suffix13179 = some suffix13191 := by decide +kernel

private theorem ok_root_5 : run_root T3_5 suffix13191 = some suffix13193 := by decide +kernel

private theorem ok_root_6 : run_root T3_6 suffix13193 = some suffix13206 := by decide +kernel

private theorem ok_root_7 : run_root T3_7 suffix13206 = some suffix13243 := by decide +kernel

private theorem ok_root_8 : run_root T3_8 suffix13243 = some suffix13258 := by decide +kernel

private theorem ok_root_9 : run_root T3_9 suffix13258 = some suffix13265 := by decide +kernel

private theorem ok_root_10 : run_root T3_10 suffix13265 = some suffix13276 := by decide +kernel

private theorem ok_root_11 : run_root T3_11 suffix13276 = some suffix13289 := by decide +kernel

private theorem ok_root : top3L cfg t2cfg (leafLH labs2 labT2 408) ((cfg.W0.add T1_6.v).add T2_11.v) T1_6 T2_11 L3 L4 L5 suffix0 = some suffix13289 := by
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
theorem checked : subL cfg t2cfg (leafLH labs2 labT2 408) T1_6 T2_11 L3 L4 L5 hints = true :=
  congrArg Option.isSome ok_root

#print axioms checked
run_cmd do
  for ax in ← Lean.collectAxioms ``checked do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do throwError "unexpected axiom {ax}"

end NoFourMUBs.KernelAtlas.X.SC175.Replay06_11

namespace NoFourMUBs.KernelAtlas.X.SC175
open NoFourMUBs.KernelAtlas
theorem sub2_6_11 : subL cfg t2cfg (leafLH labs2 labT2 408) T1_6 T2_11 L3 L4 L5 hs_6_11 = true := by
  rw [Replay06_11.original]
  exact Replay06_11.checked
#print axioms sub2_6_11
run_cmd do
  for ax in ← Lean.collectAxioms ``sub2_6_11 do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"
end NoFourMUBs.KernelAtlas.X.SC175
