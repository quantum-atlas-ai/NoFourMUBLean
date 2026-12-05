import KernelAtlas.X.SC175.ReplaySteps
import KernelAtlas.X.SC175.L2Data
import KernelAtlas.X.SC175.HintData.Cell09_02
import KernelAtlas.Tangent2L
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay09_02
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

private theorem prepend {f : CT → List ℕ → Option (List ℕ)} {v : CT} {vs : List CT} {start next final : List ℕ}
    (first : f v start = some next) (rest : allH vs f next = some final) :
    allH (v::vs) f start = some final := by
  change (f v start).bind (allH vs f) = some final
  rw [first]
  exact rest

private noncomputable def run_root (v : CT) : List ℕ → Option (List ℕ) :=
  top4L cfg t2cfg (leafLH labs2 labT2 408) (((cfg.W0.add T1_9.v).add T2_2.v).add v.v) T1_9 T2_2 v L4 L5

private theorem ok_root_0 : run_root T3_0 suffix0 = some suffix31 := by decide +kernel

private noncomputable def run_root_1 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_9.v).add T2_2.v).add T3_1.v).add v.v) T1_9 T2_2 T3_1 v L5

private theorem ok_root_1_0 : run_root_1 T4_0 suffix31 = some suffix31 := by decide +kernel

private theorem ok_root_1_1 : run_root_1 T4_1 suffix31 = some suffix34 := by decide +kernel

private theorem ok_root_1_2 : run_root_1 T4_2 suffix34 = some suffix37 := by decide +kernel

private theorem ok_root_1_3 : run_root_1 T4_3 suffix37 = some suffix49 := by decide +kernel

private noncomputable def run_root_1_4 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_9.v).add T2_2.v).add T3_1.v).add T4_4.v).add v.v) T1_9 T2_2 T3_1 T4_4 v

private theorem ok_root_1_4_0 : run_root_1_4 T5_0 suffix49 = some suffix98 := by decide +kernel

private theorem ok_root_1_4_1 : run_root_1_4 T5_1 suffix98 = some suffix99 := by decide +kernel

private theorem ok_root_1_4_2 : run_root_1_4 T5_2 suffix99 = some suffix99 := by decide +kernel

private theorem ok_root_1_4_3 : run_root_1_4 T5_3 suffix99 = some suffix99 := by decide +kernel

private theorem ok_root_1_4_4 : run_root_1_4 T5_4 suffix99 = some suffix99 := by decide +kernel

private theorem ok_root_1_4_5 : run_root_1_4 T5_5 suffix99 = some suffix99 := by decide +kernel

private theorem ok_root_1_4_6 : run_root_1_4 T5_6 suffix99 = some suffix99 := by decide +kernel

private theorem ok_root_1_4_7 : run_root_1_4 T5_7 suffix99 = some suffix99 := by decide +kernel

private theorem ok_root_1_4_8 : run_root_1_4 T5_8 suffix99 = some suffix99 := by decide +kernel

private theorem ok_root_1_4_9 : run_root_1_4 T5_9 suffix99 = some suffix100 := by decide +kernel

private theorem ok_root_1_4_10_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_2.l.v).add T3_1.l.v).add T4_4.l.v).add T5_10.l.v) T1_9.l T2_2.l T3_1.l T4_4.l T5_10.l suffix101 = some suffix102 := by decide +kernel

private theorem ok_root_1_4_10_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_2.l.v).add T3_1.l.v).add T4_4.l.v).add T5_10.r.v) T1_9.l T2_2.l T3_1.l T4_4.l T5_10.r suffix102 = some suffix187 := by decide +kernel

private theorem ok_root_1_4_10_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_2.l.v).add T3_1.l.v).add T4_4.r.v).add T5_10.l.v) T1_9.l T2_2.l T3_1.l T4_4.r T5_10.l suffix187 = some suffix188 := by decide +kernel

private theorem ok_root_1_4_10_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_2.l.v).add T3_1.l.v).add T4_4.r.v).add T5_10.r.v) T1_9.l T2_2.l T3_1.l T4_4.r T5_10.r suffix188 = some suffix348 := by decide +kernel

private theorem ok_root_1_4_10_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_2.l.v).add T3_1.r.v).add T4_4.l.v).add T5_10.l.v) T1_9.l T2_2.l T3_1.r T4_4.l T5_10.l suffix348 = some suffix349 := by decide +kernel

private theorem ok_root_1_4_10_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_2.l.v).add T3_1.r.v).add T4_4.l.v).add T5_10.r.v) T1_9.l T2_2.l T3_1.r T4_4.l T5_10.r suffix349 = some suffix420 := by decide +kernel

private theorem ok_root_1_4_10_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_2.l.v).add T3_1.r.v).add T4_4.r.v).add T5_10.l.v) T1_9.l T2_2.l T3_1.r T4_4.r T5_10.l suffix420 = some suffix421 := by decide +kernel

private theorem ok_root_1_4_10_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_2.l.v).add T3_1.r.v).add T4_4.r.v).add T5_10.r.v) T1_9.l T2_2.l T3_1.r T4_4.r T5_10.r suffix421 = some suffix595 := by decide +kernel

private theorem ok_root_1_4_10_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_2.r.v).add T3_1.l.v).add T4_4.l.v).add T5_10.l.v) T1_9.l T2_2.r T3_1.l T4_4.l T5_10.l suffix595 = some suffix596 := by decide +kernel

private theorem ok_root_1_4_10_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_2.r.v).add T3_1.l.v).add T4_4.l.v).add T5_10.r.v) T1_9.l T2_2.r T3_1.l T4_4.l T5_10.r suffix596 = some suffix639 := by decide +kernel

private theorem ok_root_1_4_10_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_2.r.v).add T3_1.l.v).add T4_4.r.v).add T5_10.l.v) T1_9.l T2_2.r T3_1.l T4_4.r T5_10.l suffix639 = some suffix640 := by decide +kernel

private theorem ok_root_1_4_10_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_2.r.v).add T3_1.l.v).add T4_4.r.v).add T5_10.r.v) T1_9.l T2_2.r T3_1.l T4_4.r T5_10.r suffix640 = some suffix719 := by decide +kernel

private theorem ok_root_1_4_10_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_2.r.v).add T3_1.r.v).add T4_4.l.v).add T5_10.l.v) T1_9.l T2_2.r T3_1.r T4_4.l T5_10.l suffix719 = some suffix720 := by decide +kernel

private theorem ok_root_1_4_10_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_2.r.v).add T3_1.r.v).add T4_4.l.v).add T5_10.r.v) T1_9.l T2_2.r T3_1.r T4_4.l T5_10.r suffix720 = some suffix757 := by decide +kernel

private theorem ok_root_1_4_10_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_2.r.v).add T3_1.r.v).add T4_4.r.v).add T5_10.l.v) T1_9.l T2_2.r T3_1.r T4_4.r T5_10.l suffix757 = some suffix758 := by decide +kernel

private theorem ok_root_1_4_10_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_2.r.v).add T3_1.r.v).add T4_4.r.v).add T5_10.r.v) T1_9.l T2_2.r T3_1.r T4_4.r T5_10.r suffix758 = some suffix850 := by decide +kernel

private theorem ok_root_1_4_10_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_2.l.v).add T3_1.l.v).add T4_4.l.v).add T5_10.l.v) T1_9.r T2_2.l T3_1.l T4_4.l T5_10.l suffix850 = some suffix850 := by decide +kernel

private theorem ok_root_1_4_10_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_2.l.v).add T3_1.l.v).add T4_4.l.v).add T5_10.r.v) T1_9.r T2_2.l T3_1.l T4_4.l T5_10.r suffix850 = some suffix850 := by decide +kernel

private theorem ok_root_1_4_10_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_2.l.v).add T3_1.l.v).add T4_4.r.v).add T5_10.l.v) T1_9.r T2_2.l T3_1.l T4_4.r T5_10.l suffix850 = some suffix850 := by decide +kernel

private theorem ok_root_1_4_10_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_2.l.v).add T3_1.l.v).add T4_4.r.v).add T5_10.r.v) T1_9.r T2_2.l T3_1.l T4_4.r T5_10.r suffix850 = some suffix851 := by decide +kernel

private theorem ok_root_1_4_10_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_2.l.v).add T3_1.r.v).add T4_4.l.v).add T5_10.l.v) T1_9.r T2_2.l T3_1.r T4_4.l T5_10.l suffix851 = some suffix851 := by decide +kernel

private theorem ok_root_1_4_10_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_2.l.v).add T3_1.r.v).add T4_4.l.v).add T5_10.r.v) T1_9.r T2_2.l T3_1.r T4_4.l T5_10.r suffix851 = some suffix851 := by decide +kernel

private theorem ok_root_1_4_10_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_2.l.v).add T3_1.r.v).add T4_4.r.v).add T5_10.l.v) T1_9.r T2_2.l T3_1.r T4_4.r T5_10.l suffix851 = some suffix851 := by decide +kernel

private theorem ok_root_1_4_10_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_2.l.v).add T3_1.r.v).add T4_4.r.v).add T5_10.r.v) T1_9.r T2_2.l T3_1.r T4_4.r T5_10.r suffix851 = some suffix852 := by decide +kernel

private theorem ok_root_1_4_10_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_2.r.v).add T3_1.l.v).add T4_4.l.v).add T5_10.l.v) T1_9.r T2_2.r T3_1.l T4_4.l T5_10.l suffix852 = some suffix852 := by decide +kernel

private theorem ok_root_1_4_10_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_2.r.v).add T3_1.l.v).add T4_4.l.v).add T5_10.r.v) T1_9.r T2_2.r T3_1.l T4_4.l T5_10.r suffix852 = some suffix853 := by decide +kernel

private theorem ok_root_1_4_10_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_2.r.v).add T3_1.l.v).add T4_4.r.v).add T5_10.l.v) T1_9.r T2_2.r T3_1.l T4_4.r T5_10.l suffix853 = some suffix853 := by decide +kernel

private theorem ok_root_1_4_10_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_2.r.v).add T3_1.l.v).add T4_4.r.v).add T5_10.r.v) T1_9.r T2_2.r T3_1.l T4_4.r T5_10.r suffix853 = some suffix854 := by decide +kernel

private theorem ok_root_1_4_10_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_2.r.v).add T3_1.r.v).add T4_4.l.v).add T5_10.l.v) T1_9.r T2_2.r T3_1.r T4_4.l T5_10.l suffix854 = some suffix854 := by decide +kernel

private theorem ok_root_1_4_10_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_2.r.v).add T3_1.r.v).add T4_4.l.v).add T5_10.r.v) T1_9.r T2_2.r T3_1.r T4_4.l T5_10.r suffix854 = some suffix855 := by decide +kernel

private theorem ok_root_1_4_10_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_2.r.v).add T3_1.r.v).add T4_4.r.v).add T5_10.l.v) T1_9.r T2_2.r T3_1.r T4_4.r T5_10.l suffix855 = some suffix855 := by decide +kernel

private theorem ok_root_1_4_10_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_2.r.v).add T3_1.r.v).add T4_4.r.v).add T5_10.r.v) T1_9.r T2_2.r T3_1.r T4_4.r T5_10.r suffix855 = some suffix857 := by decide +kernel

private theorem ok_root_1_4_10 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_9.v).add T2_2.v).add T3_1.v).add T4_4.v).add T5_10.v) T1_9 T2_2 T3_1 T4_4 T5_10 suffix100 = some suffix857 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_9 T2_2 T3_1 T4_4 T5_10 suffix101 = some suffix857
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix850)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix595)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix348)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix187)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix102)
            · exact ok_root_1_4_10_b0
            · exact ok_root_1_4_10_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix188)
            · exact ok_root_1_4_10_b2
            · exact ok_root_1_4_10_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix420)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix349)
            · exact ok_root_1_4_10_b4
            · exact ok_root_1_4_10_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix421)
            · exact ok_root_1_4_10_b6
            · exact ok_root_1_4_10_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix719)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix639)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix596)
            · exact ok_root_1_4_10_b8
            · exact ok_root_1_4_10_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix640)
            · exact ok_root_1_4_10_b10
            · exact ok_root_1_4_10_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix757)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix720)
            · exact ok_root_1_4_10_b12
            · exact ok_root_1_4_10_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix758)
            · exact ok_root_1_4_10_b14
            · exact ok_root_1_4_10_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix852)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix851)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix850)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix850)
            · exact ok_root_1_4_10_b16
            · exact ok_root_1_4_10_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix850)
            · exact ok_root_1_4_10_b18
            · exact ok_root_1_4_10_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix851)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix851)
            · exact ok_root_1_4_10_b20
            · exact ok_root_1_4_10_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix851)
            · exact ok_root_1_4_10_b22
            · exact ok_root_1_4_10_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix854)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix853)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix852)
            · exact ok_root_1_4_10_b24
            · exact ok_root_1_4_10_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix853)
            · exact ok_root_1_4_10_b26
            · exact ok_root_1_4_10_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix855)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix854)
            · exact ok_root_1_4_10_b28
            · exact ok_root_1_4_10_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix855)
            · exact ok_root_1_4_10_b30
            · exact ok_root_1_4_10_b31

private theorem ok_root_1_4_11_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_2.l.v).add T3_1.l.v).add T4_4.l.v).add T5_11.l.v) T1_9.l T2_2.l T3_1.l T4_4.l T5_11.l suffix858 = some suffix1015 := by decide +kernel

private theorem ok_root_1_4_11_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_2.l.v).add T3_1.l.v).add T4_4.l.v).add T5_11.r.v) T1_9.l T2_2.l T3_1.l T4_4.l T5_11.r suffix1015 = some suffix1087 := by decide +kernel

private theorem ok_root_1_4_11_b2_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.l.l.v).add T3_1.l.l.v).add T4_4.r.l.v).add T5_11.l.l.v) T1_9.l.l T2_2.l.l T3_1.l.l T4_4.r.l T5_11.l.l suffix1088 = some suffix1089 := by decide +kernel

private theorem ok_root_1_4_11_b2_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.l.l.v).add T3_1.l.l.v).add T4_4.r.l.v).add T5_11.l.r.v) T1_9.l.l T2_2.l.l T3_1.l.l T4_4.r.l T5_11.l.r suffix1089 = some suffix1090 := by decide +kernel

private theorem ok_root_1_4_11_b2_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.l.l.v).add T3_1.l.l.v).add T4_4.r.r.v).add T5_11.l.l.v) T1_9.l.l T2_2.l.l T3_1.l.l T4_4.r.r T5_11.l.l suffix1090 = some suffix1091 := by decide +kernel

private theorem ok_root_1_4_11_b2_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.l.l.v).add T3_1.l.l.v).add T4_4.r.r.v).add T5_11.l.r.v) T1_9.l.l T2_2.l.l T3_1.l.l T4_4.r.r T5_11.l.r suffix1091 = some suffix1092 := by decide +kernel

private theorem ok_root_1_4_11_b2_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.l.l.v).add T3_1.l.r.v).add T4_4.r.l.v).add T5_11.l.l.v) T1_9.l.l T2_2.l.l T3_1.l.r T4_4.r.l T5_11.l.l suffix1092 = some suffix1125 := by decide +kernel

private theorem ok_root_1_4_11_b2_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.l.l.v).add T3_1.l.r.v).add T4_4.r.l.v).add T5_11.l.r.v) T1_9.l.l T2_2.l.l T3_1.l.r T4_4.r.l T5_11.l.r suffix1125 = some suffix1158 := by decide +kernel

private theorem ok_root_1_4_11_b2_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.l.l.v).add T3_1.l.r.v).add T4_4.r.r.v).add T5_11.l.l.v) T1_9.l.l T2_2.l.l T3_1.l.r T4_4.r.r T5_11.l.l suffix1158 = some suffix1188 := by decide +kernel

private theorem ok_root_1_4_11_b2_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.l.l.v).add T3_1.l.r.v).add T4_4.r.r.v).add T5_11.l.r.v) T1_9.l.l T2_2.l.l T3_1.l.r T4_4.r.r T5_11.l.r suffix1188 = some suffix1221 := by decide +kernel

private theorem ok_root_1_4_11_b2_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.l.r.v).add T3_1.l.l.v).add T4_4.r.l.v).add T5_11.l.l.v) T1_9.l.l T2_2.l.r T3_1.l.l T4_4.r.l T5_11.l.l suffix1221 = some suffix1222 := by decide +kernel

private theorem ok_root_1_4_11_b2_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.l.r.v).add T3_1.l.l.v).add T4_4.r.l.v).add T5_11.l.r.v) T1_9.l.l T2_2.l.r T3_1.l.l T4_4.r.l T5_11.l.r suffix1222 = some suffix1223 := by decide +kernel

private theorem ok_root_1_4_11_b2_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.l.r.v).add T3_1.l.l.v).add T4_4.r.r.v).add T5_11.l.l.v) T1_9.l.l T2_2.l.r T3_1.l.l T4_4.r.r T5_11.l.l suffix1223 = some suffix1224 := by decide +kernel

private theorem ok_root_1_4_11_b2_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.l.r.v).add T3_1.l.l.v).add T4_4.r.r.v).add T5_11.l.r.v) T1_9.l.l T2_2.l.r T3_1.l.l T4_4.r.r T5_11.l.r suffix1224 = some suffix1225 := by decide +kernel

private theorem ok_root_1_4_11_b2_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.l.r.v).add T3_1.l.r.v).add T4_4.r.l.v).add T5_11.l.l.v) T1_9.l.l T2_2.l.r T3_1.l.r T4_4.r.l T5_11.l.l suffix1225 = some suffix1258 := by decide +kernel

private theorem ok_root_1_4_11_b2_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.l.r.v).add T3_1.l.r.v).add T4_4.r.l.v).add T5_11.l.r.v) T1_9.l.l T2_2.l.r T3_1.l.r T4_4.r.l T5_11.l.r suffix1258 = some suffix1291 := by decide +kernel

private theorem ok_root_1_4_11_b2_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.l.r.v).add T3_1.l.r.v).add T4_4.r.r.v).add T5_11.l.l.v) T1_9.l.l T2_2.l.r T3_1.l.r T4_4.r.r T5_11.l.l suffix1291 = some suffix1324 := by decide +kernel

private theorem ok_root_1_4_11_b2_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.l.r.v).add T3_1.l.r.v).add T4_4.r.r.v).add T5_11.l.r.v) T1_9.l.l T2_2.l.r T3_1.l.r T4_4.r.r T5_11.l.r suffix1324 = some suffix1357 := by decide +kernel

private theorem ok_root_1_4_11_b2_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_2.l.l.v).add T3_1.l.l.v).add T4_4.r.l.v).add T5_11.l.l.v) T1_9.l.r T2_2.l.l T3_1.l.l T4_4.r.l T5_11.l.l suffix1357 = some suffix1358 := by decide +kernel

private theorem ok_root_1_4_11_b2_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_2.l.l.v).add T3_1.l.l.v).add T4_4.r.l.v).add T5_11.l.r.v) T1_9.l.r T2_2.l.l T3_1.l.l T4_4.r.l T5_11.l.r suffix1358 = some suffix1359 := by decide +kernel

private theorem ok_root_1_4_11_b2_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_2.l.l.v).add T3_1.l.l.v).add T4_4.r.r.v).add T5_11.l.l.v) T1_9.l.r T2_2.l.l T3_1.l.l T4_4.r.r T5_11.l.l suffix1359 = some suffix1360 := by decide +kernel

private theorem ok_root_1_4_11_b2_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_2.l.l.v).add T3_1.l.l.v).add T4_4.r.r.v).add T5_11.l.r.v) T1_9.l.r T2_2.l.l T3_1.l.l T4_4.r.r T5_11.l.r suffix1360 = some suffix1361 := by decide +kernel

private theorem ok_root_1_4_11_b2_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_2.l.l.v).add T3_1.l.r.v).add T4_4.r.l.v).add T5_11.l.l.v) T1_9.l.r T2_2.l.l T3_1.l.r T4_4.r.l T5_11.l.l suffix1361 = some suffix1389 := by decide +kernel

private theorem ok_root_1_4_11_b2_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_2.l.l.v).add T3_1.l.r.v).add T4_4.r.l.v).add T5_11.l.r.v) T1_9.l.r T2_2.l.l T3_1.l.r T4_4.r.l T5_11.l.r suffix1389 = some suffix1422 := by decide +kernel

private theorem ok_root_1_4_11_b2_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_2.l.l.v).add T3_1.l.r.v).add T4_4.r.r.v).add T5_11.l.l.v) T1_9.l.r T2_2.l.l T3_1.l.r T4_4.r.r T5_11.l.l suffix1422 = some suffix1438 := by decide +kernel

private theorem ok_root_1_4_11_b2_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_2.l.l.v).add T3_1.l.r.v).add T4_4.r.r.v).add T5_11.l.r.v) T1_9.l.r T2_2.l.l T3_1.l.r T4_4.r.r T5_11.l.r suffix1438 = some suffix1467 := by decide +kernel

private theorem ok_root_1_4_11_b2_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_2.l.r.v).add T3_1.l.l.v).add T4_4.r.l.v).add T5_11.l.l.v) T1_9.l.r T2_2.l.r T3_1.l.l T4_4.r.l T5_11.l.l suffix1467 = some suffix1468 := by decide +kernel

private theorem ok_root_1_4_11_b2_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_2.l.r.v).add T3_1.l.l.v).add T4_4.r.l.v).add T5_11.l.r.v) T1_9.l.r T2_2.l.r T3_1.l.l T4_4.r.l T5_11.l.r suffix1468 = some suffix1469 := by decide +kernel

private theorem ok_root_1_4_11_b2_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_2.l.r.v).add T3_1.l.l.v).add T4_4.r.r.v).add T5_11.l.l.v) T1_9.l.r T2_2.l.r T3_1.l.l T4_4.r.r T5_11.l.l suffix1469 = some suffix1470 := by decide +kernel

private theorem ok_root_1_4_11_b2_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_2.l.r.v).add T3_1.l.l.v).add T4_4.r.r.v).add T5_11.l.r.v) T1_9.l.r T2_2.l.r T3_1.l.l T4_4.r.r T5_11.l.r suffix1470 = some suffix1471 := by decide +kernel

private theorem ok_root_1_4_11_b2_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_2.l.r.v).add T3_1.l.r.v).add T4_4.r.l.v).add T5_11.l.l.v) T1_9.l.r T2_2.l.r T3_1.l.r T4_4.r.l T5_11.l.l suffix1471 = some suffix1504 := by decide +kernel

private theorem ok_root_1_4_11_b2_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_2.l.r.v).add T3_1.l.r.v).add T4_4.r.l.v).add T5_11.l.r.v) T1_9.l.r T2_2.l.r T3_1.l.r T4_4.r.l T5_11.l.r suffix1504 = some suffix1537 := by decide +kernel

private theorem ok_root_1_4_11_b2_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_2.l.r.v).add T3_1.l.r.v).add T4_4.r.r.v).add T5_11.l.l.v) T1_9.l.r T2_2.l.r T3_1.l.r T4_4.r.r T5_11.l.l suffix1537 = some suffix1569 := by decide +kernel

private theorem ok_root_1_4_11_b2_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_2.l.r.v).add T3_1.l.r.v).add T4_4.r.r.v).add T5_11.l.r.v) T1_9.l.r T2_2.l.r T3_1.l.r T4_4.r.r T5_11.l.r suffix1569 = some suffix1602 := by decide +kernel

private theorem ok_root_1_4_11_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_2.l.v).add T3_1.l.v).add T4_4.r.v).add T5_11.l.v) T1_9.l T2_2.l T3_1.l T4_4.r T5_11.l suffix1087 = some suffix1602 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_9.l T2_2.l T3_1.l T4_4.r T5_11.l suffix1088 = some suffix1602
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1357)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1221)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1092)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1090)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1089)
            · exact ok_root_1_4_11_b2_b0
            · exact ok_root_1_4_11_b2_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1091)
            · exact ok_root_1_4_11_b2_b2
            · exact ok_root_1_4_11_b2_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1158)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1125)
            · exact ok_root_1_4_11_b2_b4
            · exact ok_root_1_4_11_b2_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1188)
            · exact ok_root_1_4_11_b2_b6
            · exact ok_root_1_4_11_b2_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1225)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1223)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1222)
            · exact ok_root_1_4_11_b2_b8
            · exact ok_root_1_4_11_b2_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1224)
            · exact ok_root_1_4_11_b2_b10
            · exact ok_root_1_4_11_b2_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1291)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1258)
            · exact ok_root_1_4_11_b2_b12
            · exact ok_root_1_4_11_b2_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1324)
            · exact ok_root_1_4_11_b2_b14
            · exact ok_root_1_4_11_b2_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1467)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1361)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1359)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1358)
            · exact ok_root_1_4_11_b2_b16
            · exact ok_root_1_4_11_b2_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1360)
            · exact ok_root_1_4_11_b2_b18
            · exact ok_root_1_4_11_b2_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1422)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1389)
            · exact ok_root_1_4_11_b2_b20
            · exact ok_root_1_4_11_b2_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1438)
            · exact ok_root_1_4_11_b2_b22
            · exact ok_root_1_4_11_b2_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1471)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1469)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1468)
            · exact ok_root_1_4_11_b2_b24
            · exact ok_root_1_4_11_b2_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1470)
            · exact ok_root_1_4_11_b2_b26
            · exact ok_root_1_4_11_b2_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1537)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1504)
            · exact ok_root_1_4_11_b2_b28
            · exact ok_root_1_4_11_b2_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1569)
            · exact ok_root_1_4_11_b2_b30
            · exact ok_root_1_4_11_b2_b31

private theorem ok_root_1_4_11_b3_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.l.l.v).add T3_1.l.l.v).add T4_4.r.l.v).add T5_11.r.l.v) T1_9.l.l T2_2.l.l T3_1.l.l T4_4.r.l T5_11.r.l suffix1603 = some suffix1604 := by decide +kernel

private theorem ok_root_1_4_11_b3_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.l.l.v).add T3_1.l.l.v).add T4_4.r.l.v).add T5_11.r.r.v) T1_9.l.l T2_2.l.l T3_1.l.l T4_4.r.l T5_11.r.r suffix1604 = some suffix1605 := by decide +kernel

private theorem ok_root_1_4_11_b3_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.l.l.v).add T3_1.l.l.v).add T4_4.r.r.v).add T5_11.r.l.v) T1_9.l.l T2_2.l.l T3_1.l.l T4_4.r.r T5_11.r.l suffix1605 = some suffix1606 := by decide +kernel

private theorem ok_root_1_4_11_b3_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.l.l.v).add T3_1.l.l.v).add T4_4.r.r.v).add T5_11.r.r.v) T1_9.l.l T2_2.l.l T3_1.l.l T4_4.r.r T5_11.r.r suffix1606 = some suffix1606 := by decide +kernel

private theorem ok_root_1_4_11_b3_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.l.l.v).add T3_1.l.r.v).add T4_4.r.l.v).add T5_11.r.l.v) T1_9.l.l T2_2.l.l T3_1.l.r T4_4.r.l T5_11.r.l suffix1606 = some suffix1639 := by decide +kernel

private theorem ok_root_1_4_11_b3_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.l.l.v).add T3_1.l.r.v).add T4_4.r.l.v).add T5_11.r.r.v) T1_9.l.l T2_2.l.l T3_1.l.r T4_4.r.l T5_11.r.r suffix1639 = some suffix1640 := by decide +kernel

private theorem ok_root_1_4_11_b3_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.l.l.v).add T3_1.l.r.v).add T4_4.r.r.v).add T5_11.r.l.v) T1_9.l.l T2_2.l.l T3_1.l.r T4_4.r.r T5_11.r.l suffix1640 = some suffix1672 := by decide +kernel

private theorem ok_root_1_4_11_b3_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.l.l.v).add T3_1.l.r.v).add T4_4.r.r.v).add T5_11.r.r.v) T1_9.l.l T2_2.l.l T3_1.l.r T4_4.r.r T5_11.r.r suffix1672 = some suffix1682 := by decide +kernel

private theorem ok_root_1_4_11_b3_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.l.r.v).add T3_1.l.l.v).add T4_4.r.l.v).add T5_11.r.l.v) T1_9.l.l T2_2.l.r T3_1.l.l T4_4.r.l T5_11.r.l suffix1682 = some suffix1683 := by decide +kernel

private theorem ok_root_1_4_11_b3_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.l.r.v).add T3_1.l.l.v).add T4_4.r.l.v).add T5_11.r.r.v) T1_9.l.l T2_2.l.r T3_1.l.l T4_4.r.l T5_11.r.r suffix1683 = some suffix1683 := by decide +kernel

private theorem ok_root_1_4_11_b3_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.l.r.v).add T3_1.l.l.v).add T4_4.r.r.v).add T5_11.r.l.v) T1_9.l.l T2_2.l.r T3_1.l.l T4_4.r.r T5_11.r.l suffix1683 = some suffix1684 := by decide +kernel

private theorem ok_root_1_4_11_b3_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.l.r.v).add T3_1.l.l.v).add T4_4.r.r.v).add T5_11.r.r.v) T1_9.l.l T2_2.l.r T3_1.l.l T4_4.r.r T5_11.r.r suffix1684 = some suffix1684 := by decide +kernel

private theorem ok_root_1_4_11_b3_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.l.r.v).add T3_1.l.r.v).add T4_4.r.l.v).add T5_11.r.l.v) T1_9.l.l T2_2.l.r T3_1.l.r T4_4.r.l T5_11.r.l suffix1684 = some suffix1717 := by decide +kernel

private theorem ok_root_1_4_11_b3_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.l.r.v).add T3_1.l.r.v).add T4_4.r.l.v).add T5_11.r.r.v) T1_9.l.l T2_2.l.r T3_1.l.r T4_4.r.l T5_11.r.r suffix1717 = some suffix1730 := by decide +kernel

private theorem ok_root_1_4_11_b3_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.l.r.v).add T3_1.l.r.v).add T4_4.r.r.v).add T5_11.r.l.v) T1_9.l.l T2_2.l.r T3_1.l.r T4_4.r.r T5_11.r.l suffix1730 = some suffix1761 := by decide +kernel

private theorem ok_root_1_4_11_b3_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.l.r.v).add T3_1.l.r.v).add T4_4.r.r.v).add T5_11.r.r.v) T1_9.l.l T2_2.l.r T3_1.l.r T4_4.r.r T5_11.r.r suffix1761 = some suffix1770 := by decide +kernel

private theorem ok_root_1_4_11_b3_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_2.l.l.v).add T3_1.l.l.v).add T4_4.r.l.v).add T5_11.r.l.v) T1_9.l.r T2_2.l.l T3_1.l.l T4_4.r.l T5_11.r.l suffix1770 = some suffix1771 := by decide +kernel

private theorem ok_root_1_4_11_b3_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_2.l.l.v).add T3_1.l.l.v).add T4_4.r.l.v).add T5_11.r.r.v) T1_9.l.r T2_2.l.l T3_1.l.l T4_4.r.l T5_11.r.r suffix1771 = some suffix1771 := by decide +kernel

private theorem ok_root_1_4_11_b3_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_2.l.l.v).add T3_1.l.l.v).add T4_4.r.r.v).add T5_11.r.l.v) T1_9.l.r T2_2.l.l T3_1.l.l T4_4.r.r T5_11.r.l suffix1771 = some suffix1772 := by decide +kernel

private theorem ok_root_1_4_11_b3_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_2.l.l.v).add T3_1.l.l.v).add T4_4.r.r.v).add T5_11.r.r.v) T1_9.l.r T2_2.l.l T3_1.l.l T4_4.r.r T5_11.r.r suffix1772 = some suffix1772 := by decide +kernel

private theorem ok_root_1_4_11_b3_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_2.l.l.v).add T3_1.l.r.v).add T4_4.r.l.v).add T5_11.r.l.v) T1_9.l.r T2_2.l.l T3_1.l.r T4_4.r.l T5_11.r.l suffix1772 = some suffix1803 := by decide +kernel

private theorem ok_root_1_4_11_b3_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_2.l.l.v).add T3_1.l.r.v).add T4_4.r.l.v).add T5_11.r.r.v) T1_9.l.r T2_2.l.l T3_1.l.r T4_4.r.l T5_11.r.r suffix1803 = some suffix1804 := by decide +kernel

private theorem ok_root_1_4_11_b3_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_2.l.l.v).add T3_1.l.r.v).add T4_4.r.r.v).add T5_11.r.l.v) T1_9.l.r T2_2.l.l T3_1.l.r T4_4.r.r T5_11.r.l suffix1804 = some suffix1836 := by decide +kernel

private theorem ok_root_1_4_11_b3_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_2.l.l.v).add T3_1.l.r.v).add T4_4.r.r.v).add T5_11.r.r.v) T1_9.l.r T2_2.l.l T3_1.l.r T4_4.r.r T5_11.r.r suffix1836 = some suffix1837 := by decide +kernel

private theorem ok_root_1_4_11_b3_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_2.l.r.v).add T3_1.l.l.v).add T4_4.r.l.v).add T5_11.r.l.v) T1_9.l.r T2_2.l.r T3_1.l.l T4_4.r.l T5_11.r.l suffix1837 = some suffix1838 := by decide +kernel

private theorem ok_root_1_4_11_b3_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_2.l.r.v).add T3_1.l.l.v).add T4_4.r.l.v).add T5_11.r.r.v) T1_9.l.r T2_2.l.r T3_1.l.l T4_4.r.l T5_11.r.r suffix1838 = some suffix1838 := by decide +kernel

private theorem ok_root_1_4_11_b3_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_2.l.r.v).add T3_1.l.l.v).add T4_4.r.r.v).add T5_11.r.l.v) T1_9.l.r T2_2.l.r T3_1.l.l T4_4.r.r T5_11.r.l suffix1838 = some suffix1839 := by decide +kernel

private theorem ok_root_1_4_11_b3_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_2.l.r.v).add T3_1.l.l.v).add T4_4.r.r.v).add T5_11.r.r.v) T1_9.l.r T2_2.l.r T3_1.l.l T4_4.r.r T5_11.r.r suffix1839 = some suffix1839 := by decide +kernel

private theorem ok_root_1_4_11_b3_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_2.l.r.v).add T3_1.l.r.v).add T4_4.r.l.v).add T5_11.r.l.v) T1_9.l.r T2_2.l.r T3_1.l.r T4_4.r.l T5_11.r.l suffix1839 = some suffix1870 := by decide +kernel

private theorem ok_root_1_4_11_b3_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_2.l.r.v).add T3_1.l.r.v).add T4_4.r.l.v).add T5_11.r.r.v) T1_9.l.r T2_2.l.r T3_1.l.r T4_4.r.l T5_11.r.r suffix1870 = some suffix1871 := by decide +kernel

private theorem ok_root_1_4_11_b3_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_2.l.r.v).add T3_1.l.r.v).add T4_4.r.r.v).add T5_11.r.l.v) T1_9.l.r T2_2.l.r T3_1.l.r T4_4.r.r T5_11.r.l suffix1871 = some suffix1904 := by decide +kernel

private theorem ok_root_1_4_11_b3_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_2.l.r.v).add T3_1.l.r.v).add T4_4.r.r.v).add T5_11.r.r.v) T1_9.l.r T2_2.l.r T3_1.l.r T4_4.r.r T5_11.r.r suffix1904 = some suffix1919 := by decide +kernel

private theorem ok_root_1_4_11_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_2.l.v).add T3_1.l.v).add T4_4.r.v).add T5_11.r.v) T1_9.l T2_2.l T3_1.l T4_4.r T5_11.r suffix1602 = some suffix1919 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_9.l T2_2.l T3_1.l T4_4.r T5_11.r suffix1603 = some suffix1919
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1770)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1682)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1606)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1605)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1604)
            · exact ok_root_1_4_11_b3_b0
            · exact ok_root_1_4_11_b3_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1606)
            · exact ok_root_1_4_11_b3_b2
            · exact ok_root_1_4_11_b3_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1640)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1639)
            · exact ok_root_1_4_11_b3_b4
            · exact ok_root_1_4_11_b3_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1672)
            · exact ok_root_1_4_11_b3_b6
            · exact ok_root_1_4_11_b3_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1684)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1683)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1683)
            · exact ok_root_1_4_11_b3_b8
            · exact ok_root_1_4_11_b3_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1684)
            · exact ok_root_1_4_11_b3_b10
            · exact ok_root_1_4_11_b3_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1730)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1717)
            · exact ok_root_1_4_11_b3_b12
            · exact ok_root_1_4_11_b3_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1761)
            · exact ok_root_1_4_11_b3_b14
            · exact ok_root_1_4_11_b3_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1837)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1772)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1771)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1771)
            · exact ok_root_1_4_11_b3_b16
            · exact ok_root_1_4_11_b3_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1772)
            · exact ok_root_1_4_11_b3_b18
            · exact ok_root_1_4_11_b3_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1804)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1803)
            · exact ok_root_1_4_11_b3_b20
            · exact ok_root_1_4_11_b3_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1836)
            · exact ok_root_1_4_11_b3_b22
            · exact ok_root_1_4_11_b3_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1839)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1838)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1838)
            · exact ok_root_1_4_11_b3_b24
            · exact ok_root_1_4_11_b3_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1839)
            · exact ok_root_1_4_11_b3_b26
            · exact ok_root_1_4_11_b3_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1871)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1870)
            · exact ok_root_1_4_11_b3_b28
            · exact ok_root_1_4_11_b3_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1904)
            · exact ok_root_1_4_11_b3_b30
            · exact ok_root_1_4_11_b3_b31

private theorem ok_root_1_4_11_b4_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.l.l.v).add T3_1.r.l.v).add T4_4.l.l.v).add T5_11.l.l.v) T1_9.l.l T2_2.l.l T3_1.r.l T4_4.l.l T5_11.l.l suffix1920 = some suffix1921 := by decide +kernel

private theorem ok_root_1_4_11_b4_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.l.l.v).add T3_1.r.l.v).add T4_4.l.l.v).add T5_11.l.r.v) T1_9.l.l T2_2.l.l T3_1.r.l T4_4.l.l T5_11.l.r suffix1921 = some suffix1922 := by decide +kernel

private theorem ok_root_1_4_11_b4_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.l.l.v).add T3_1.r.l.v).add T4_4.l.r.v).add T5_11.l.l.v) T1_9.l.l T2_2.l.l T3_1.r.l T4_4.l.r T5_11.l.l suffix1922 = some suffix1955 := by decide +kernel

private theorem ok_root_1_4_11_b4_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.l.l.v).add T3_1.r.l.v).add T4_4.l.r.v).add T5_11.l.r.v) T1_9.l.l T2_2.l.l T3_1.r.l T4_4.l.r T5_11.l.r suffix1955 = some suffix1988 := by decide +kernel

private theorem ok_root_1_4_11_b4_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.l.l.v).add T3_1.r.r.v).add T4_4.l.l.v).add T5_11.l.l.v) T1_9.l.l T2_2.l.l T3_1.r.r T4_4.l.l T5_11.l.l suffix1988 = some suffix1989 := by decide +kernel

private theorem ok_root_1_4_11_b4_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.l.l.v).add T3_1.r.r.v).add T4_4.l.l.v).add T5_11.l.r.v) T1_9.l.l T2_2.l.l T3_1.r.r T4_4.l.l T5_11.l.r suffix1989 = some suffix1990 := by decide +kernel

private theorem ok_root_1_4_11_b4_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.l.l.v).add T3_1.r.r.v).add T4_4.l.r.v).add T5_11.l.l.v) T1_9.l.l T2_2.l.l T3_1.r.r T4_4.l.r T5_11.l.l suffix1990 = some suffix2015 := by decide +kernel

private theorem ok_root_1_4_11_b4_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.l.l.v).add T3_1.r.r.v).add T4_4.l.r.v).add T5_11.l.r.v) T1_9.l.l T2_2.l.l T3_1.r.r T4_4.l.r T5_11.l.r suffix2015 = some suffix2048 := by decide +kernel

private theorem ok_root_1_4_11_b4_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.l.r.v).add T3_1.r.l.v).add T4_4.l.l.v).add T5_11.l.l.v) T1_9.l.l T2_2.l.r T3_1.r.l T4_4.l.l T5_11.l.l suffix2048 = some suffix2049 := by decide +kernel

private theorem ok_root_1_4_11_b4_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.l.r.v).add T3_1.r.l.v).add T4_4.l.l.v).add T5_11.l.r.v) T1_9.l.l T2_2.l.r T3_1.r.l T4_4.l.l T5_11.l.r suffix2049 = some suffix2050 := by decide +kernel

private theorem ok_root_1_4_11_b4_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.l.r.v).add T3_1.r.l.v).add T4_4.l.r.v).add T5_11.l.l.v) T1_9.l.l T2_2.l.r T3_1.r.l T4_4.l.r T5_11.l.l suffix2050 = some suffix2083 := by decide +kernel

private theorem ok_root_1_4_11_b4_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.l.r.v).add T3_1.r.l.v).add T4_4.l.r.v).add T5_11.l.r.v) T1_9.l.l T2_2.l.r T3_1.r.l T4_4.l.r T5_11.l.r suffix2083 = some suffix2116 := by decide +kernel

private theorem ok_root_1_4_11_b4_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.l.r.v).add T3_1.r.r.v).add T4_4.l.l.v).add T5_11.l.l.v) T1_9.l.l T2_2.l.r T3_1.r.r T4_4.l.l T5_11.l.l suffix2116 = some suffix2117 := by decide +kernel

private theorem ok_root_1_4_11_b4_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.l.r.v).add T3_1.r.r.v).add T4_4.l.l.v).add T5_11.l.r.v) T1_9.l.l T2_2.l.r T3_1.r.r T4_4.l.l T5_11.l.r suffix2117 = some suffix2118 := by decide +kernel

private theorem ok_root_1_4_11_b4_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.l.r.v).add T3_1.r.r.v).add T4_4.l.r.v).add T5_11.l.l.v) T1_9.l.l T2_2.l.r T3_1.r.r T4_4.l.r T5_11.l.l suffix2118 = some suffix2149 := by decide +kernel

private theorem ok_root_1_4_11_b4_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.l.r.v).add T3_1.r.r.v).add T4_4.l.r.v).add T5_11.l.r.v) T1_9.l.l T2_2.l.r T3_1.r.r T4_4.l.r T5_11.l.r suffix2149 = some suffix2182 := by decide +kernel

private theorem ok_root_1_4_11_b4_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_2.l.l.v).add T3_1.r.l.v).add T4_4.l.l.v).add T5_11.l.l.v) T1_9.l.r T2_2.l.l T3_1.r.l T4_4.l.l T5_11.l.l suffix2182 = some suffix2183 := by decide +kernel

private theorem ok_root_1_4_11_b4_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_2.l.l.v).add T3_1.r.l.v).add T4_4.l.l.v).add T5_11.l.r.v) T1_9.l.r T2_2.l.l T3_1.r.l T4_4.l.l T5_11.l.r suffix2183 = some suffix2184 := by decide +kernel

private theorem ok_root_1_4_11_b4_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_2.l.l.v).add T3_1.r.l.v).add T4_4.l.r.v).add T5_11.l.l.v) T1_9.l.r T2_2.l.l T3_1.r.l T4_4.l.r T5_11.l.l suffix2184 = some suffix2185 := by decide +kernel

private theorem ok_root_1_4_11_b4_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_2.l.l.v).add T3_1.r.l.v).add T4_4.l.r.v).add T5_11.l.r.v) T1_9.l.r T2_2.l.l T3_1.r.l T4_4.l.r T5_11.l.r suffix2185 = some suffix2186 := by decide +kernel

private theorem ok_root_1_4_11_b4_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_2.l.l.v).add T3_1.r.r.v).add T4_4.l.l.v).add T5_11.l.l.v) T1_9.l.r T2_2.l.l T3_1.r.r T4_4.l.l T5_11.l.l suffix2186 = some suffix2186 := by decide +kernel

private theorem ok_root_1_4_11_b4_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_2.l.l.v).add T3_1.r.r.v).add T4_4.l.l.v).add T5_11.l.r.v) T1_9.l.r T2_2.l.l T3_1.r.r T4_4.l.l T5_11.l.r suffix2186 = some suffix2186 := by decide +kernel

private theorem ok_root_1_4_11_b4_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_2.l.l.v).add T3_1.r.r.v).add T4_4.l.r.v).add T5_11.l.l.v) T1_9.l.r T2_2.l.l T3_1.r.r T4_4.l.r T5_11.l.l suffix2186 = some suffix2187 := by decide +kernel

private theorem ok_root_1_4_11_b4_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_2.l.l.v).add T3_1.r.r.v).add T4_4.l.r.v).add T5_11.l.r.v) T1_9.l.r T2_2.l.l T3_1.r.r T4_4.l.r T5_11.l.r suffix2187 = some suffix2188 := by decide +kernel

private theorem ok_root_1_4_11_b4_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_2.l.r.v).add T3_1.r.l.v).add T4_4.l.l.v).add T5_11.l.l.v) T1_9.l.r T2_2.l.r T3_1.r.l T4_4.l.l T5_11.l.l suffix2188 = some suffix2189 := by decide +kernel

private theorem ok_root_1_4_11_b4_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_2.l.r.v).add T3_1.r.l.v).add T4_4.l.l.v).add T5_11.l.r.v) T1_9.l.r T2_2.l.r T3_1.r.l T4_4.l.l T5_11.l.r suffix2189 = some suffix2190 := by decide +kernel

private theorem ok_root_1_4_11_b4_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_2.l.r.v).add T3_1.r.l.v).add T4_4.l.r.v).add T5_11.l.l.v) T1_9.l.r T2_2.l.r T3_1.r.l T4_4.l.r T5_11.l.l suffix2190 = some suffix2191 := by decide +kernel

private theorem ok_root_1_4_11_b4_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_2.l.r.v).add T3_1.r.l.v).add T4_4.l.r.v).add T5_11.l.r.v) T1_9.l.r T2_2.l.r T3_1.r.l T4_4.l.r T5_11.l.r suffix2191 = some suffix2192 := by decide +kernel

private theorem ok_root_1_4_11_b4_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_2.l.r.v).add T3_1.r.r.v).add T4_4.l.l.v).add T5_11.l.l.v) T1_9.l.r T2_2.l.r T3_1.r.r T4_4.l.l T5_11.l.l suffix2192 = some suffix2192 := by decide +kernel

private theorem ok_root_1_4_11_b4_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_2.l.r.v).add T3_1.r.r.v).add T4_4.l.l.v).add T5_11.l.r.v) T1_9.l.r T2_2.l.r T3_1.r.r T4_4.l.l T5_11.l.r suffix2192 = some suffix2192 := by decide +kernel

private theorem ok_root_1_4_11_b4_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_2.l.r.v).add T3_1.r.r.v).add T4_4.l.r.v).add T5_11.l.l.v) T1_9.l.r T2_2.l.r T3_1.r.r T4_4.l.r T5_11.l.l suffix2192 = some suffix2193 := by decide +kernel

private theorem ok_root_1_4_11_b4_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_2.l.r.v).add T3_1.r.r.v).add T4_4.l.r.v).add T5_11.l.r.v) T1_9.l.r T2_2.l.r T3_1.r.r T4_4.l.r T5_11.l.r suffix2193 = some suffix2194 := by decide +kernel

private theorem ok_root_1_4_11_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_2.l.v).add T3_1.r.v).add T4_4.l.v).add T5_11.l.v) T1_9.l T2_2.l T3_1.r T4_4.l T5_11.l suffix1919 = some suffix2194 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_9.l T2_2.l T3_1.r T4_4.l T5_11.l suffix1920 = some suffix2194
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2182)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2048)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1988)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1922)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1921)
            · exact ok_root_1_4_11_b4_b0
            · exact ok_root_1_4_11_b4_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1955)
            · exact ok_root_1_4_11_b4_b2
            · exact ok_root_1_4_11_b4_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1990)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1989)
            · exact ok_root_1_4_11_b4_b4
            · exact ok_root_1_4_11_b4_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2015)
            · exact ok_root_1_4_11_b4_b6
            · exact ok_root_1_4_11_b4_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2116)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2050)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2049)
            · exact ok_root_1_4_11_b4_b8
            · exact ok_root_1_4_11_b4_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2083)
            · exact ok_root_1_4_11_b4_b10
            · exact ok_root_1_4_11_b4_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2118)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2117)
            · exact ok_root_1_4_11_b4_b12
            · exact ok_root_1_4_11_b4_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2149)
            · exact ok_root_1_4_11_b4_b14
            · exact ok_root_1_4_11_b4_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2188)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2186)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2184)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2183)
            · exact ok_root_1_4_11_b4_b16
            · exact ok_root_1_4_11_b4_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2185)
            · exact ok_root_1_4_11_b4_b18
            · exact ok_root_1_4_11_b4_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2186)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2186)
            · exact ok_root_1_4_11_b4_b20
            · exact ok_root_1_4_11_b4_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2187)
            · exact ok_root_1_4_11_b4_b22
            · exact ok_root_1_4_11_b4_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2192)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2190)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2189)
            · exact ok_root_1_4_11_b4_b24
            · exact ok_root_1_4_11_b4_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2191)
            · exact ok_root_1_4_11_b4_b26
            · exact ok_root_1_4_11_b4_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2192)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2192)
            · exact ok_root_1_4_11_b4_b28
            · exact ok_root_1_4_11_b4_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2193)
            · exact ok_root_1_4_11_b4_b30
            · exact ok_root_1_4_11_b4_b31

private theorem ok_root_1_4_11_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_2.l.v).add T3_1.r.v).add T4_4.l.v).add T5_11.r.v) T1_9.l T2_2.l T3_1.r T4_4.l T5_11.r suffix2194 = some suffix2380 := by decide +kernel

private theorem ok_root_1_4_11_b6_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.l.l.v).add T3_1.r.l.v).add T4_4.r.l.v).add T5_11.l.l.v) T1_9.l.l T2_2.l.l T3_1.r.l T4_4.r.l T5_11.l.l suffix2381 = some suffix2414 := by decide +kernel

private theorem ok_root_1_4_11_b6_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.l.l.v).add T3_1.r.l.v).add T4_4.r.l.v).add T5_11.l.r.v) T1_9.l.l T2_2.l.l T3_1.r.l T4_4.r.l T5_11.l.r suffix2414 = some suffix2447 := by decide +kernel

private theorem ok_root_1_4_11_b6_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.l.l.v).add T3_1.r.l.v).add T4_4.r.r.v).add T5_11.l.l.v) T1_9.l.l T2_2.l.l T3_1.r.l T4_4.r.r T5_11.l.l suffix2447 = some suffix2480 := by decide +kernel

private theorem ok_root_1_4_11_b6_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.l.l.v).add T3_1.r.l.v).add T4_4.r.r.v).add T5_11.l.r.v) T1_9.l.l T2_2.l.l T3_1.r.l T4_4.r.r T5_11.l.r suffix2480 = some suffix2513 := by decide +kernel

private theorem ok_root_1_4_11_b6_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.l.l.v).add T3_1.r.r.v).add T4_4.r.l.v).add T5_11.l.l.v) T1_9.l.l T2_2.l.l T3_1.r.r T4_4.r.l T5_11.l.l suffix2513 = some suffix2544 := by decide +kernel

private theorem ok_root_1_4_11_b6_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.l.l.v).add T3_1.r.r.v).add T4_4.r.l.v).add T5_11.l.r.v) T1_9.l.l T2_2.l.l T3_1.r.r T4_4.r.l T5_11.l.r suffix2544 = some suffix2577 := by decide +kernel

private theorem ok_root_1_4_11_b6_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.l.l.v).add T3_1.r.r.v).add T4_4.r.r.v).add T5_11.l.l.v) T1_9.l.l T2_2.l.l T3_1.r.r T4_4.r.r T5_11.l.l suffix2577 = some suffix2600 := by decide +kernel

private theorem ok_root_1_4_11_b6_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.l.l.v).add T3_1.r.r.v).add T4_4.r.r.v).add T5_11.l.r.v) T1_9.l.l T2_2.l.l T3_1.r.r T4_4.r.r T5_11.l.r suffix2600 = some suffix2633 := by decide +kernel

private theorem ok_root_1_4_11_b6_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.l.r.v).add T3_1.r.l.v).add T4_4.r.l.v).add T5_11.l.l.v) T1_9.l.l T2_2.l.r T3_1.r.l T4_4.r.l T5_11.l.l suffix2633 = some suffix2666 := by decide +kernel

private theorem ok_root_1_4_11_b6_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.l.r.v).add T3_1.r.l.v).add T4_4.r.l.v).add T5_11.l.r.v) T1_9.l.l T2_2.l.r T3_1.r.l T4_4.r.l T5_11.l.r suffix2666 = some suffix2699 := by decide +kernel

private theorem ok_root_1_4_11_b6_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.l.r.v).add T3_1.r.l.v).add T4_4.r.r.v).add T5_11.l.l.v) T1_9.l.l T2_2.l.r T3_1.r.l T4_4.r.r T5_11.l.l suffix2699 = some suffix2732 := by decide +kernel

private theorem ok_root_1_4_11_b6_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.l.r.v).add T3_1.r.l.v).add T4_4.r.r.v).add T5_11.l.r.v) T1_9.l.l T2_2.l.r T3_1.r.l T4_4.r.r T5_11.l.r suffix2732 = some suffix2765 := by decide +kernel

private theorem ok_root_1_4_11_b6_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.l.r.v).add T3_1.r.r.v).add T4_4.r.l.v).add T5_11.l.l.v) T1_9.l.l T2_2.l.r T3_1.r.r T4_4.r.l T5_11.l.l suffix2765 = some suffix2798 := by decide +kernel

private theorem ok_root_1_4_11_b6_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.l.r.v).add T3_1.r.r.v).add T4_4.r.l.v).add T5_11.l.r.v) T1_9.l.l T2_2.l.r T3_1.r.r T4_4.r.l T5_11.l.r suffix2798 = some suffix2831 := by decide +kernel

private theorem ok_root_1_4_11_b6_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.l.r.v).add T3_1.r.r.v).add T4_4.r.r.v).add T5_11.l.l.v) T1_9.l.l T2_2.l.r T3_1.r.r T4_4.r.r T5_11.l.l suffix2831 = some suffix2864 := by decide +kernel

private theorem ok_root_1_4_11_b6_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.l.r.v).add T3_1.r.r.v).add T4_4.r.r.v).add T5_11.l.r.v) T1_9.l.l T2_2.l.r T3_1.r.r T4_4.r.r T5_11.l.r suffix2864 = some suffix2897 := by decide +kernel

private theorem ok_root_1_4_11_b6_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_2.l.l.v).add T3_1.r.l.v).add T4_4.r.l.v).add T5_11.l.l.v) T1_9.l.r T2_2.l.l T3_1.r.l T4_4.r.l T5_11.l.l suffix2897 = some suffix2925 := by decide +kernel

private theorem ok_root_1_4_11_b6_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_2.l.l.v).add T3_1.r.l.v).add T4_4.r.l.v).add T5_11.l.r.v) T1_9.l.r T2_2.l.l T3_1.r.l T4_4.r.l T5_11.l.r suffix2925 = some suffix2958 := by decide +kernel

private theorem ok_root_1_4_11_b6_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_2.l.l.v).add T3_1.r.l.v).add T4_4.r.r.v).add T5_11.l.l.v) T1_9.l.r T2_2.l.l T3_1.r.l T4_4.r.r T5_11.l.l suffix2958 = some suffix2982 := by decide +kernel

private theorem ok_root_1_4_11_b6_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_2.l.l.v).add T3_1.r.l.v).add T4_4.r.r.v).add T5_11.l.r.v) T1_9.l.r T2_2.l.l T3_1.r.l T4_4.r.r T5_11.l.r suffix2982 = some suffix3015 := by decide +kernel

private theorem ok_root_1_4_11_b6_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_2.l.l.v).add T3_1.r.r.v).add T4_4.r.l.v).add T5_11.l.l.v) T1_9.l.r T2_2.l.l T3_1.r.r T4_4.r.l T5_11.l.l suffix3015 = some suffix3016 := by decide +kernel

private theorem ok_root_1_4_11_b6_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_2.l.l.v).add T3_1.r.r.v).add T4_4.r.l.v).add T5_11.l.r.v) T1_9.l.r T2_2.l.l T3_1.r.r T4_4.r.l T5_11.l.r suffix3016 = some suffix3045 := by decide +kernel

private theorem ok_root_1_4_11_b6_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_2.l.l.v).add T3_1.r.r.v).add T4_4.r.r.v).add T5_11.l.l.v) T1_9.l.r T2_2.l.l T3_1.r.r T4_4.r.r T5_11.l.l suffix3045 = some suffix3055 := by decide +kernel

private theorem ok_root_1_4_11_b6_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_2.l.l.v).add T3_1.r.r.v).add T4_4.r.r.v).add T5_11.l.r.v) T1_9.l.r T2_2.l.l T3_1.r.r T4_4.r.r T5_11.l.r suffix3055 = some suffix3084 := by decide +kernel

private theorem ok_root_1_4_11_b6_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_2.l.r.v).add T3_1.r.l.v).add T4_4.r.l.v).add T5_11.l.l.v) T1_9.l.r T2_2.l.r T3_1.r.l T4_4.r.l T5_11.l.l suffix3084 = some suffix3117 := by decide +kernel

private theorem ok_root_1_4_11_b6_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_2.l.r.v).add T3_1.r.l.v).add T4_4.r.l.v).add T5_11.l.r.v) T1_9.l.r T2_2.l.r T3_1.r.l T4_4.r.l T5_11.l.r suffix3117 = some suffix3150 := by decide +kernel

private theorem ok_root_1_4_11_b6_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_2.l.r.v).add T3_1.r.l.v).add T4_4.r.r.v).add T5_11.l.l.v) T1_9.l.r T2_2.l.r T3_1.r.l T4_4.r.r T5_11.l.l suffix3150 = some suffix3183 := by decide +kernel

private theorem ok_root_1_4_11_b6_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_2.l.r.v).add T3_1.r.l.v).add T4_4.r.r.v).add T5_11.l.r.v) T1_9.l.r T2_2.l.r T3_1.r.l T4_4.r.r T5_11.l.r suffix3183 = some suffix3216 := by decide +kernel

private theorem ok_root_1_4_11_b6_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_2.l.r.v).add T3_1.r.r.v).add T4_4.r.l.v).add T5_11.l.l.v) T1_9.l.r T2_2.l.r T3_1.r.r T4_4.r.l T5_11.l.l suffix3216 = some suffix3240 := by decide +kernel

private theorem ok_root_1_4_11_b6_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_2.l.r.v).add T3_1.r.r.v).add T4_4.r.l.v).add T5_11.l.r.v) T1_9.l.r T2_2.l.r T3_1.r.r T4_4.r.l T5_11.l.r suffix3240 = some suffix3273 := by decide +kernel

private theorem ok_root_1_4_11_b6_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_2.l.r.v).add T3_1.r.r.v).add T4_4.r.r.v).add T5_11.l.l.v) T1_9.l.r T2_2.l.r T3_1.r.r T4_4.r.r T5_11.l.l suffix3273 = some suffix3293 := by decide +kernel

private theorem ok_root_1_4_11_b6_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_2.l.r.v).add T3_1.r.r.v).add T4_4.r.r.v).add T5_11.l.r.v) T1_9.l.r T2_2.l.r T3_1.r.r T4_4.r.r T5_11.l.r suffix3293 = some suffix3326 := by decide +kernel

private theorem ok_root_1_4_11_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_2.l.v).add T3_1.r.v).add T4_4.r.v).add T5_11.l.v) T1_9.l T2_2.l T3_1.r T4_4.r T5_11.l suffix2380 = some suffix3326 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_9.l T2_2.l T3_1.r T4_4.r T5_11.l suffix2381 = some suffix3326
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2897)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2633)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2513)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2447)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2414)
            · exact ok_root_1_4_11_b6_b0
            · exact ok_root_1_4_11_b6_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2480)
            · exact ok_root_1_4_11_b6_b2
            · exact ok_root_1_4_11_b6_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2577)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2544)
            · exact ok_root_1_4_11_b6_b4
            · exact ok_root_1_4_11_b6_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2600)
            · exact ok_root_1_4_11_b6_b6
            · exact ok_root_1_4_11_b6_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2765)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2699)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2666)
            · exact ok_root_1_4_11_b6_b8
            · exact ok_root_1_4_11_b6_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2732)
            · exact ok_root_1_4_11_b6_b10
            · exact ok_root_1_4_11_b6_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2831)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2798)
            · exact ok_root_1_4_11_b6_b12
            · exact ok_root_1_4_11_b6_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2864)
            · exact ok_root_1_4_11_b6_b14
            · exact ok_root_1_4_11_b6_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3084)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3015)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2958)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2925)
            · exact ok_root_1_4_11_b6_b16
            · exact ok_root_1_4_11_b6_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2982)
            · exact ok_root_1_4_11_b6_b18
            · exact ok_root_1_4_11_b6_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3045)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3016)
            · exact ok_root_1_4_11_b6_b20
            · exact ok_root_1_4_11_b6_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3055)
            · exact ok_root_1_4_11_b6_b22
            · exact ok_root_1_4_11_b6_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3216)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3150)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3117)
            · exact ok_root_1_4_11_b6_b24
            · exact ok_root_1_4_11_b6_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3183)
            · exact ok_root_1_4_11_b6_b26
            · exact ok_root_1_4_11_b6_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3273)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3240)
            · exact ok_root_1_4_11_b6_b28
            · exact ok_root_1_4_11_b6_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3293)
            · exact ok_root_1_4_11_b6_b30
            · exact ok_root_1_4_11_b6_b31

private theorem ok_root_1_4_11_b7_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.l.l.v).add T3_1.r.l.v).add T4_4.r.l.v).add T5_11.r.l.v) T1_9.l.l T2_2.l.l T3_1.r.l T4_4.r.l T5_11.r.l suffix3327 = some suffix3360 := by decide +kernel

private theorem ok_root_1_4_11_b7_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.l.l.v).add T3_1.r.l.v).add T4_4.r.l.v).add T5_11.r.r.v) T1_9.l.l T2_2.l.l T3_1.r.l T4_4.r.l T5_11.r.r suffix3360 = some suffix3393 := by decide +kernel

private theorem ok_root_1_4_11_b7_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.l.l.v).add T3_1.r.l.v).add T4_4.r.r.v).add T5_11.r.l.v) T1_9.l.l T2_2.l.l T3_1.r.l T4_4.r.r T5_11.r.l suffix3393 = some suffix3426 := by decide +kernel

private theorem ok_root_1_4_11_b7_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.l.l.v).add T3_1.r.l.v).add T4_4.r.r.v).add T5_11.r.r.v) T1_9.l.l T2_2.l.l T3_1.r.l T4_4.r.r T5_11.r.r suffix3426 = some suffix3453 := by decide +kernel

private theorem ok_root_1_4_11_b7_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.l.l.v).add T3_1.r.r.v).add T4_4.r.l.v).add T5_11.r.l.v) T1_9.l.l T2_2.l.l T3_1.r.r T4_4.r.l T5_11.r.l suffix3453 = some suffix3486 := by decide +kernel

private theorem ok_root_1_4_11_b7_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.l.l.v).add T3_1.r.r.v).add T4_4.r.l.v).add T5_11.r.r.v) T1_9.l.l T2_2.l.l T3_1.r.r T4_4.r.l T5_11.r.r suffix3486 = some suffix3487 := by decide +kernel

private theorem ok_root_1_4_11_b7_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.l.l.v).add T3_1.r.r.v).add T4_4.r.r.v).add T5_11.r.l.v) T1_9.l.l T2_2.l.l T3_1.r.r T4_4.r.r T5_11.r.l suffix3487 = some suffix3519 := by decide +kernel

private theorem ok_root_1_4_11_b7_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.l.l.v).add T3_1.r.r.v).add T4_4.r.r.v).add T5_11.r.r.v) T1_9.l.l T2_2.l.l T3_1.r.r T4_4.r.r T5_11.r.r suffix3519 = some suffix3520 := by decide +kernel

private theorem ok_root_1_4_11_b7_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.l.r.v).add T3_1.r.l.v).add T4_4.r.l.v).add T5_11.r.l.v) T1_9.l.l T2_2.l.r T3_1.r.l T4_4.r.l T5_11.r.l suffix3520 = some suffix3553 := by decide +kernel

private theorem ok_root_1_4_11_b7_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.l.r.v).add T3_1.r.l.v).add T4_4.r.l.v).add T5_11.r.r.v) T1_9.l.l T2_2.l.r T3_1.r.l T4_4.r.l T5_11.r.r suffix3553 = some suffix3585 := by decide +kernel

private theorem ok_root_1_4_11_b7_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.l.r.v).add T3_1.r.l.v).add T4_4.r.r.v).add T5_11.r.l.v) T1_9.l.l T2_2.l.r T3_1.r.l T4_4.r.r T5_11.r.l suffix3585 = some suffix3618 := by decide +kernel

private theorem ok_root_1_4_11_b7_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.l.r.v).add T3_1.r.l.v).add T4_4.r.r.v).add T5_11.r.r.v) T1_9.l.l T2_2.l.r T3_1.r.l T4_4.r.r T5_11.r.r suffix3618 = some suffix3649 := by decide +kernel

private theorem ok_root_1_4_11_b7_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.l.r.v).add T3_1.r.r.v).add T4_4.r.l.v).add T5_11.r.l.v) T1_9.l.l T2_2.l.r T3_1.r.r T4_4.r.l T5_11.r.l suffix3649 = some suffix3682 := by decide +kernel

private theorem ok_root_1_4_11_b7_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.l.r.v).add T3_1.r.r.v).add T4_4.r.l.v).add T5_11.r.r.v) T1_9.l.l T2_2.l.r T3_1.r.r T4_4.r.l T5_11.r.r suffix3682 = some suffix3715 := by decide +kernel

private theorem ok_root_1_4_11_b7_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.l.r.v).add T3_1.r.r.v).add T4_4.r.r.v).add T5_11.r.l.v) T1_9.l.l T2_2.l.r T3_1.r.r T4_4.r.r T5_11.r.l suffix3715 = some suffix3748 := by decide +kernel

private theorem ok_root_1_4_11_b7_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.l.r.v).add T3_1.r.r.v).add T4_4.r.r.v).add T5_11.r.r.v) T1_9.l.l T2_2.l.r T3_1.r.r T4_4.r.r T5_11.r.r suffix3748 = some suffix3780 := by decide +kernel

private theorem ok_root_1_4_11_b7_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_2.l.l.v).add T3_1.r.l.v).add T4_4.r.l.v).add T5_11.r.l.v) T1_9.l.r T2_2.l.l T3_1.r.l T4_4.r.l T5_11.r.l suffix3780 = some suffix3813 := by decide +kernel

private theorem ok_root_1_4_11_b7_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_2.l.l.v).add T3_1.r.l.v).add T4_4.r.l.v).add T5_11.r.r.v) T1_9.l.r T2_2.l.l T3_1.r.l T4_4.r.l T5_11.r.r suffix3813 = some suffix3843 := by decide +kernel

private theorem ok_root_1_4_11_b7_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_2.l.l.v).add T3_1.r.l.v).add T4_4.r.r.v).add T5_11.r.l.v) T1_9.l.r T2_2.l.l T3_1.r.l T4_4.r.r T5_11.r.l suffix3843 = some suffix3876 := by decide +kernel

private theorem ok_root_1_4_11_b7_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_2.l.l.v).add T3_1.r.l.v).add T4_4.r.r.v).add T5_11.r.r.v) T1_9.l.r T2_2.l.l T3_1.r.l T4_4.r.r T5_11.r.r suffix3876 = some suffix3909 := by decide +kernel

private theorem ok_root_1_4_11_b7_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_2.l.l.v).add T3_1.r.r.v).add T4_4.r.l.v).add T5_11.r.l.v) T1_9.l.r T2_2.l.l T3_1.r.r T4_4.r.l T5_11.r.l suffix3909 = some suffix3942 := by decide +kernel

private theorem ok_root_1_4_11_b7_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_2.l.l.v).add T3_1.r.r.v).add T4_4.r.l.v).add T5_11.r.r.v) T1_9.l.r T2_2.l.l T3_1.r.r T4_4.r.l T5_11.r.r suffix3942 = some suffix3943 := by decide +kernel

private theorem ok_root_1_4_11_b7_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_2.l.l.v).add T3_1.r.r.v).add T4_4.r.r.v).add T5_11.r.l.v) T1_9.l.r T2_2.l.l T3_1.r.r T4_4.r.r T5_11.r.l suffix3943 = some suffix3976 := by decide +kernel

private theorem ok_root_1_4_11_b7_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_2.l.l.v).add T3_1.r.r.v).add T4_4.r.r.v).add T5_11.r.r.v) T1_9.l.r T2_2.l.l T3_1.r.r T4_4.r.r T5_11.r.r suffix3976 = some suffix4002 := by decide +kernel

private theorem ok_root_1_4_11_b7_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_2.l.r.v).add T3_1.r.l.v).add T4_4.r.l.v).add T5_11.r.l.v) T1_9.l.r T2_2.l.r T3_1.r.l T4_4.r.l T5_11.r.l suffix4002 = some suffix4035 := by decide +kernel

private theorem ok_root_1_4_11_b7_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_2.l.r.v).add T3_1.r.l.v).add T4_4.r.l.v).add T5_11.r.r.v) T1_9.l.r T2_2.l.r T3_1.r.l T4_4.r.l T5_11.r.r suffix4035 = some suffix4065 := by decide +kernel

private theorem ok_root_1_4_11_b7_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_2.l.r.v).add T3_1.r.l.v).add T4_4.r.r.v).add T5_11.r.l.v) T1_9.l.r T2_2.l.r T3_1.r.l T4_4.r.r T5_11.r.l suffix4065 = some suffix4098 := by decide +kernel

private theorem ok_root_1_4_11_b7_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_2.l.r.v).add T3_1.r.l.v).add T4_4.r.r.v).add T5_11.r.r.v) T1_9.l.r T2_2.l.r T3_1.r.l T4_4.r.r T5_11.r.r suffix4098 = some suffix4131 := by decide +kernel

private theorem ok_root_1_4_11_b7_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_2.l.r.v).add T3_1.r.r.v).add T4_4.r.l.v).add T5_11.r.l.v) T1_9.l.r T2_2.l.r T3_1.r.r T4_4.r.l T5_11.r.l suffix4131 = some suffix4164 := by decide +kernel

private theorem ok_root_1_4_11_b7_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_2.l.r.v).add T3_1.r.r.v).add T4_4.r.l.v).add T5_11.r.r.v) T1_9.l.r T2_2.l.r T3_1.r.r T4_4.r.l T5_11.r.r suffix4164 = some suffix4165 := by decide +kernel

private theorem ok_root_1_4_11_b7_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_2.l.r.v).add T3_1.r.r.v).add T4_4.r.r.v).add T5_11.r.l.v) T1_9.l.r T2_2.l.r T3_1.r.r T4_4.r.r T5_11.r.l suffix4165 = some suffix4198 := by decide +kernel

private theorem ok_root_1_4_11_b7_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_2.l.r.v).add T3_1.r.r.v).add T4_4.r.r.v).add T5_11.r.r.v) T1_9.l.r T2_2.l.r T3_1.r.r T4_4.r.r T5_11.r.r suffix4198 = some suffix4231 := by decide +kernel

private theorem ok_root_1_4_11_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_2.l.v).add T3_1.r.v).add T4_4.r.v).add T5_11.r.v) T1_9.l T2_2.l T3_1.r T4_4.r T5_11.r suffix3326 = some suffix4231 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_9.l T2_2.l T3_1.r T4_4.r T5_11.r suffix3327 = some suffix4231
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3780)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3520)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3453)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3393)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3360)
            · exact ok_root_1_4_11_b7_b0
            · exact ok_root_1_4_11_b7_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3426)
            · exact ok_root_1_4_11_b7_b2
            · exact ok_root_1_4_11_b7_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3487)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3486)
            · exact ok_root_1_4_11_b7_b4
            · exact ok_root_1_4_11_b7_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3519)
            · exact ok_root_1_4_11_b7_b6
            · exact ok_root_1_4_11_b7_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3649)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3585)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3553)
            · exact ok_root_1_4_11_b7_b8
            · exact ok_root_1_4_11_b7_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3618)
            · exact ok_root_1_4_11_b7_b10
            · exact ok_root_1_4_11_b7_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3715)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3682)
            · exact ok_root_1_4_11_b7_b12
            · exact ok_root_1_4_11_b7_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3748)
            · exact ok_root_1_4_11_b7_b14
            · exact ok_root_1_4_11_b7_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4002)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3909)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3843)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3813)
            · exact ok_root_1_4_11_b7_b16
            · exact ok_root_1_4_11_b7_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3876)
            · exact ok_root_1_4_11_b7_b18
            · exact ok_root_1_4_11_b7_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3943)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3942)
            · exact ok_root_1_4_11_b7_b20
            · exact ok_root_1_4_11_b7_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3976)
            · exact ok_root_1_4_11_b7_b22
            · exact ok_root_1_4_11_b7_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4131)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4065)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4035)
            · exact ok_root_1_4_11_b7_b24
            · exact ok_root_1_4_11_b7_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4098)
            · exact ok_root_1_4_11_b7_b26
            · exact ok_root_1_4_11_b7_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4165)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4164)
            · exact ok_root_1_4_11_b7_b28
            · exact ok_root_1_4_11_b7_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4198)
            · exact ok_root_1_4_11_b7_b30
            · exact ok_root_1_4_11_b7_b31

private theorem ok_root_1_4_11_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_2.r.v).add T3_1.l.v).add T4_4.l.v).add T5_11.l.v) T1_9.l T2_2.r T3_1.l T4_4.l T5_11.l suffix4231 = some suffix4306 := by decide +kernel

private theorem ok_root_1_4_11_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_2.r.v).add T3_1.l.v).add T4_4.l.v).add T5_11.r.v) T1_9.l T2_2.r T3_1.l T4_4.l T5_11.r suffix4306 = some suffix4319 := by decide +kernel

private theorem ok_root_1_4_11_b10_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.r.l.v).add T3_1.l.l.v).add T4_4.r.l.v).add T5_11.l.l.v) T1_9.l.l T2_2.r.l T3_1.l.l T4_4.r.l T5_11.l.l suffix4320 = some suffix4321 := by decide +kernel

private theorem ok_root_1_4_11_b10_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.r.l.v).add T3_1.l.l.v).add T4_4.r.l.v).add T5_11.l.r.v) T1_9.l.l T2_2.r.l T3_1.l.l T4_4.r.l T5_11.l.r suffix4321 = some suffix4322 := by decide +kernel

private theorem ok_root_1_4_11_b10_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.r.l.v).add T3_1.l.l.v).add T4_4.r.r.v).add T5_11.l.l.v) T1_9.l.l T2_2.r.l T3_1.l.l T4_4.r.r T5_11.l.l suffix4322 = some suffix4323 := by decide +kernel

private theorem ok_root_1_4_11_b10_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.r.l.v).add T3_1.l.l.v).add T4_4.r.r.v).add T5_11.l.r.v) T1_9.l.l T2_2.r.l T3_1.l.l T4_4.r.r T5_11.l.r suffix4323 = some suffix4324 := by decide +kernel

private theorem ok_root_1_4_11_b10_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.r.l.v).add T3_1.l.r.v).add T4_4.r.l.v).add T5_11.l.l.v) T1_9.l.l T2_2.r.l T3_1.l.r T4_4.r.l T5_11.l.l suffix4324 = some suffix4357 := by decide +kernel

private theorem ok_root_1_4_11_b10_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.r.l.v).add T3_1.l.r.v).add T4_4.r.l.v).add T5_11.l.r.v) T1_9.l.l T2_2.r.l T3_1.l.r T4_4.r.l T5_11.l.r suffix4357 = some suffix4390 := by decide +kernel

private theorem ok_root_1_4_11_b10_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.r.l.v).add T3_1.l.r.v).add T4_4.r.r.v).add T5_11.l.l.v) T1_9.l.l T2_2.r.l T3_1.l.r T4_4.r.r T5_11.l.l suffix4390 = some suffix4423 := by decide +kernel

private theorem ok_root_1_4_11_b10_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.r.l.v).add T3_1.l.r.v).add T4_4.r.r.v).add T5_11.l.r.v) T1_9.l.l T2_2.r.l T3_1.l.r T4_4.r.r T5_11.l.r suffix4423 = some suffix4456 := by decide +kernel

private theorem ok_root_1_4_11_b10_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.r.r.v).add T3_1.l.l.v).add T4_4.r.l.v).add T5_11.l.l.v) T1_9.l.l T2_2.r.r T3_1.l.l T4_4.r.l T5_11.l.l suffix4456 = some suffix4457 := by decide +kernel

private theorem ok_root_1_4_11_b10_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.r.r.v).add T3_1.l.l.v).add T4_4.r.l.v).add T5_11.l.r.v) T1_9.l.l T2_2.r.r T3_1.l.l T4_4.r.l T5_11.l.r suffix4457 = some suffix4458 := by decide +kernel

private theorem ok_root_1_4_11_b10_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.r.r.v).add T3_1.l.l.v).add T4_4.r.r.v).add T5_11.l.l.v) T1_9.l.l T2_2.r.r T3_1.l.l T4_4.r.r T5_11.l.l suffix4458 = some suffix4459 := by decide +kernel

private theorem ok_root_1_4_11_b10_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.r.r.v).add T3_1.l.l.v).add T4_4.r.r.v).add T5_11.l.r.v) T1_9.l.l T2_2.r.r T3_1.l.l T4_4.r.r T5_11.l.r suffix4459 = some suffix4460 := by decide +kernel

private theorem ok_root_1_4_11_b10_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.r.r.v).add T3_1.l.r.v).add T4_4.r.l.v).add T5_11.l.l.v) T1_9.l.l T2_2.r.r T3_1.l.r T4_4.r.l T5_11.l.l suffix4460 = some suffix4461 := by decide +kernel

private theorem ok_root_1_4_11_b10_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.r.r.v).add T3_1.l.r.v).add T4_4.r.l.v).add T5_11.l.r.v) T1_9.l.l T2_2.r.r T3_1.l.r T4_4.r.l T5_11.l.r suffix4461 = some suffix4479 := by decide +kernel

private theorem ok_root_1_4_11_b10_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.r.r.v).add T3_1.l.r.v).add T4_4.r.r.v).add T5_11.l.l.v) T1_9.l.l T2_2.r.r T3_1.l.r T4_4.r.r T5_11.l.l suffix4479 = some suffix4480 := by decide +kernel

private theorem ok_root_1_4_11_b10_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.r.r.v).add T3_1.l.r.v).add T4_4.r.r.v).add T5_11.l.r.v) T1_9.l.l T2_2.r.r T3_1.l.r T4_4.r.r T5_11.l.r suffix4480 = some suffix4502 := by decide +kernel

private theorem ok_root_1_4_11_b10_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_2.r.l.v).add T3_1.l.l.v).add T4_4.r.l.v).add T5_11.l.l.v) T1_9.l.r T2_2.r.l T3_1.l.l T4_4.r.l T5_11.l.l suffix4502 = some suffix4503 := by decide +kernel

private theorem ok_root_1_4_11_b10_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_2.r.l.v).add T3_1.l.l.v).add T4_4.r.l.v).add T5_11.l.r.v) T1_9.l.r T2_2.r.l T3_1.l.l T4_4.r.l T5_11.l.r suffix4503 = some suffix4504 := by decide +kernel

private theorem ok_root_1_4_11_b10_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_2.r.l.v).add T3_1.l.l.v).add T4_4.r.r.v).add T5_11.l.l.v) T1_9.l.r T2_2.r.l T3_1.l.l T4_4.r.r T5_11.l.l suffix4504 = some suffix4505 := by decide +kernel

private theorem ok_root_1_4_11_b10_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_2.r.l.v).add T3_1.l.l.v).add T4_4.r.r.v).add T5_11.l.r.v) T1_9.l.r T2_2.r.l T3_1.l.l T4_4.r.r T5_11.l.r suffix4505 = some suffix4506 := by decide +kernel

private theorem ok_root_1_4_11_b10_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_2.r.l.v).add T3_1.l.r.v).add T4_4.r.l.v).add T5_11.l.l.v) T1_9.l.r T2_2.r.l T3_1.l.r T4_4.r.l T5_11.l.l suffix4506 = some suffix4537 := by decide +kernel

private theorem ok_root_1_4_11_b10_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_2.r.l.v).add T3_1.l.r.v).add T4_4.r.l.v).add T5_11.l.r.v) T1_9.l.r T2_2.r.l T3_1.l.r T4_4.r.l T5_11.l.r suffix4537 = some suffix4567 := by decide +kernel

private theorem ok_root_1_4_11_b10_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_2.r.l.v).add T3_1.l.r.v).add T4_4.r.r.v).add T5_11.l.l.v) T1_9.l.r T2_2.r.l T3_1.l.r T4_4.r.r T5_11.l.l suffix4567 = some suffix4599 := by decide +kernel

private theorem ok_root_1_4_11_b10_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_2.r.l.v).add T3_1.l.r.v).add T4_4.r.r.v).add T5_11.l.r.v) T1_9.l.r T2_2.r.l T3_1.l.r T4_4.r.r T5_11.l.r suffix4599 = some suffix4632 := by decide +kernel

private theorem ok_root_1_4_11_b10_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_2.r.r.v).add T3_1.l.l.v).add T4_4.r.l.v).add T5_11.l.l.v) T1_9.l.r T2_2.r.r T3_1.l.l T4_4.r.l T5_11.l.l suffix4632 = some suffix4633 := by decide +kernel

private theorem ok_root_1_4_11_b10_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_2.r.r.v).add T3_1.l.l.v).add T4_4.r.l.v).add T5_11.l.r.v) T1_9.l.r T2_2.r.r T3_1.l.l T4_4.r.l T5_11.l.r suffix4633 = some suffix4633 := by decide +kernel

private theorem ok_root_1_4_11_b10_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_2.r.r.v).add T3_1.l.l.v).add T4_4.r.r.v).add T5_11.l.l.v) T1_9.l.r T2_2.r.r T3_1.l.l T4_4.r.r T5_11.l.l suffix4633 = some suffix4634 := by decide +kernel

private theorem ok_root_1_4_11_b10_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_2.r.r.v).add T3_1.l.l.v).add T4_4.r.r.v).add T5_11.l.r.v) T1_9.l.r T2_2.r.r T3_1.l.l T4_4.r.r T5_11.l.r suffix4634 = some suffix4635 := by decide +kernel

private theorem ok_root_1_4_11_b10_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_2.r.r.v).add T3_1.l.r.v).add T4_4.r.l.v).add T5_11.l.l.v) T1_9.l.r T2_2.r.r T3_1.l.r T4_4.r.l T5_11.l.l suffix4635 = some suffix4636 := by decide +kernel

private theorem ok_root_1_4_11_b10_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_2.r.r.v).add T3_1.l.r.v).add T4_4.r.l.v).add T5_11.l.r.v) T1_9.l.r T2_2.r.r T3_1.l.r T4_4.r.l T5_11.l.r suffix4636 = some suffix4637 := by decide +kernel

private theorem ok_root_1_4_11_b10_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_2.r.r.v).add T3_1.l.r.v).add T4_4.r.r.v).add T5_11.l.l.v) T1_9.l.r T2_2.r.r T3_1.l.r T4_4.r.r T5_11.l.l suffix4637 = some suffix4638 := by decide +kernel

private theorem ok_root_1_4_11_b10_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_2.r.r.v).add T3_1.l.r.v).add T4_4.r.r.v).add T5_11.l.r.v) T1_9.l.r T2_2.r.r T3_1.l.r T4_4.r.r T5_11.l.r suffix4638 = some suffix4639 := by decide +kernel

private theorem ok_root_1_4_11_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_2.r.v).add T3_1.l.v).add T4_4.r.v).add T5_11.l.v) T1_9.l T2_2.r T3_1.l T4_4.r T5_11.l suffix4319 = some suffix4639 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_9.l T2_2.r T3_1.l T4_4.r T5_11.l suffix4320 = some suffix4639
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4502)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4456)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4324)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4322)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4321)
            · exact ok_root_1_4_11_b10_b0
            · exact ok_root_1_4_11_b10_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4323)
            · exact ok_root_1_4_11_b10_b2
            · exact ok_root_1_4_11_b10_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4390)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4357)
            · exact ok_root_1_4_11_b10_b4
            · exact ok_root_1_4_11_b10_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4423)
            · exact ok_root_1_4_11_b10_b6
            · exact ok_root_1_4_11_b10_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4460)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4458)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4457)
            · exact ok_root_1_4_11_b10_b8
            · exact ok_root_1_4_11_b10_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4459)
            · exact ok_root_1_4_11_b10_b10
            · exact ok_root_1_4_11_b10_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4479)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4461)
            · exact ok_root_1_4_11_b10_b12
            · exact ok_root_1_4_11_b10_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4480)
            · exact ok_root_1_4_11_b10_b14
            · exact ok_root_1_4_11_b10_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4632)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4506)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4504)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4503)
            · exact ok_root_1_4_11_b10_b16
            · exact ok_root_1_4_11_b10_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4505)
            · exact ok_root_1_4_11_b10_b18
            · exact ok_root_1_4_11_b10_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4567)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4537)
            · exact ok_root_1_4_11_b10_b20
            · exact ok_root_1_4_11_b10_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4599)
            · exact ok_root_1_4_11_b10_b22
            · exact ok_root_1_4_11_b10_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4635)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4633)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4633)
            · exact ok_root_1_4_11_b10_b24
            · exact ok_root_1_4_11_b10_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4634)
            · exact ok_root_1_4_11_b10_b26
            · exact ok_root_1_4_11_b10_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4637)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4636)
            · exact ok_root_1_4_11_b10_b28
            · exact ok_root_1_4_11_b10_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4638)
            · exact ok_root_1_4_11_b10_b30
            · exact ok_root_1_4_11_b10_b31

private theorem ok_root_1_4_11_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_2.r.v).add T3_1.l.v).add T4_4.r.v).add T5_11.r.v) T1_9.l T2_2.r T3_1.l T4_4.r T5_11.r suffix4639 = some suffix4765 := by decide +kernel

private theorem ok_root_1_4_11_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_2.r.v).add T3_1.r.v).add T4_4.l.v).add T5_11.l.v) T1_9.l T2_2.r T3_1.r T4_4.l T5_11.l suffix4765 = some suffix4885 := by decide +kernel

private theorem ok_root_1_4_11_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_2.r.v).add T3_1.r.v).add T4_4.l.v).add T5_11.r.v) T1_9.l T2_2.r T3_1.r T4_4.l T5_11.r suffix4885 = some suffix4932 := by decide +kernel

private theorem ok_root_1_4_11_b14_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.r.l.v).add T3_1.r.l.v).add T4_4.r.l.v).add T5_11.l.l.v) T1_9.l.l T2_2.r.l T3_1.r.l T4_4.r.l T5_11.l.l suffix4933 = some suffix4966 := by decide +kernel

private theorem ok_root_1_4_11_b14_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.r.l.v).add T3_1.r.l.v).add T4_4.r.l.v).add T5_11.l.r.v) T1_9.l.l T2_2.r.l T3_1.r.l T4_4.r.l T5_11.l.r suffix4966 = some suffix4999 := by decide +kernel

private theorem ok_root_1_4_11_b14_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.r.l.v).add T3_1.r.l.v).add T4_4.r.r.v).add T5_11.l.l.v) T1_9.l.l T2_2.r.l T3_1.r.l T4_4.r.r T5_11.l.l suffix4999 = some suffix5032 := by decide +kernel

private theorem ok_root_1_4_11_b14_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.r.l.v).add T3_1.r.l.v).add T4_4.r.r.v).add T5_11.l.r.v) T1_9.l.l T2_2.r.l T3_1.r.l T4_4.r.r T5_11.l.r suffix5032 = some suffix5065 := by decide +kernel

private theorem ok_root_1_4_11_b14_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.r.l.v).add T3_1.r.r.v).add T4_4.r.l.v).add T5_11.l.l.v) T1_9.l.l T2_2.r.l T3_1.r.r T4_4.r.l T5_11.l.l suffix5065 = some suffix5098 := by decide +kernel

private theorem ok_root_1_4_11_b14_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.r.l.v).add T3_1.r.r.v).add T4_4.r.l.v).add T5_11.l.r.v) T1_9.l.l T2_2.r.l T3_1.r.r T4_4.r.l T5_11.l.r suffix5098 = some suffix5131 := by decide +kernel

private theorem ok_root_1_4_11_b14_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.r.l.v).add T3_1.r.r.v).add T4_4.r.r.v).add T5_11.l.l.v) T1_9.l.l T2_2.r.l T3_1.r.r T4_4.r.r T5_11.l.l suffix5131 = some suffix5163 := by decide +kernel

private theorem ok_root_1_4_11_b14_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.r.l.v).add T3_1.r.r.v).add T4_4.r.r.v).add T5_11.l.r.v) T1_9.l.l T2_2.r.l T3_1.r.r T4_4.r.r T5_11.l.r suffix5163 = some suffix5196 := by decide +kernel

private theorem ok_root_1_4_11_b14_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.r.r.v).add T3_1.r.l.v).add T4_4.r.l.v).add T5_11.l.l.v) T1_9.l.l T2_2.r.r T3_1.r.l T4_4.r.l T5_11.l.l suffix5196 = some suffix5229 := by decide +kernel

private theorem ok_root_1_4_11_b14_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.r.r.v).add T3_1.r.l.v).add T4_4.r.l.v).add T5_11.l.r.v) T1_9.l.l T2_2.r.r T3_1.r.l T4_4.r.l T5_11.l.r suffix5229 = some suffix5261 := by decide +kernel

private theorem ok_root_1_4_11_b14_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.r.r.v).add T3_1.r.l.v).add T4_4.r.r.v).add T5_11.l.l.v) T1_9.l.l T2_2.r.r T3_1.r.l T4_4.r.r T5_11.l.l suffix5261 = some suffix5291 := by decide +kernel

private theorem ok_root_1_4_11_b14_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.r.r.v).add T3_1.r.l.v).add T4_4.r.r.v).add T5_11.l.r.v) T1_9.l.l T2_2.r.r T3_1.r.l T4_4.r.r T5_11.l.r suffix5291 = some suffix5324 := by decide +kernel

private theorem ok_root_1_4_11_b14_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.r.r.v).add T3_1.r.r.v).add T4_4.r.l.v).add T5_11.l.l.v) T1_9.l.l T2_2.r.r T3_1.r.r T4_4.r.l T5_11.l.l suffix5324 = some suffix5325 := by decide +kernel

private theorem ok_root_1_4_11_b14_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.r.r.v).add T3_1.r.r.v).add T4_4.r.l.v).add T5_11.l.r.v) T1_9.l.l T2_2.r.r T3_1.r.r T4_4.r.l T5_11.l.r suffix5325 = some suffix5326 := by decide +kernel

private theorem ok_root_1_4_11_b14_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.r.r.v).add T3_1.r.r.v).add T4_4.r.r.v).add T5_11.l.l.v) T1_9.l.l T2_2.r.r T3_1.r.r T4_4.r.r T5_11.l.l suffix5326 = some suffix5327 := by decide +kernel

private theorem ok_root_1_4_11_b14_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.r.r.v).add T3_1.r.r.v).add T4_4.r.r.v).add T5_11.l.r.v) T1_9.l.l T2_2.r.r T3_1.r.r T4_4.r.r T5_11.l.r suffix5327 = some suffix5359 := by decide +kernel

private theorem ok_root_1_4_11_b14_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_2.r.l.v).add T3_1.r.l.v).add T4_4.r.l.v).add T5_11.l.l.v) T1_9.l.r T2_2.r.l T3_1.r.l T4_4.r.l T5_11.l.l suffix5359 = some suffix5392 := by decide +kernel

private theorem ok_root_1_4_11_b14_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_2.r.l.v).add T3_1.r.l.v).add T4_4.r.l.v).add T5_11.l.r.v) T1_9.l.r T2_2.r.l T3_1.r.l T4_4.r.l T5_11.l.r suffix5392 = some suffix5425 := by decide +kernel

private theorem ok_root_1_4_11_b14_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_2.r.l.v).add T3_1.r.l.v).add T4_4.r.r.v).add T5_11.l.l.v) T1_9.l.r T2_2.r.l T3_1.r.l T4_4.r.r T5_11.l.l suffix5425 = some suffix5458 := by decide +kernel

private theorem ok_root_1_4_11_b14_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_2.r.l.v).add T3_1.r.l.v).add T4_4.r.r.v).add T5_11.l.r.v) T1_9.l.r T2_2.r.l T3_1.r.l T4_4.r.r T5_11.l.r suffix5458 = some suffix5491 := by decide +kernel

private theorem ok_root_1_4_11_b14_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_2.r.l.v).add T3_1.r.r.v).add T4_4.r.l.v).add T5_11.l.l.v) T1_9.l.r T2_2.r.l T3_1.r.r T4_4.r.l T5_11.l.l suffix5491 = some suffix5515 := by decide +kernel

private theorem ok_root_1_4_11_b14_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_2.r.l.v).add T3_1.r.r.v).add T4_4.r.l.v).add T5_11.l.r.v) T1_9.l.r T2_2.r.l T3_1.r.r T4_4.r.l T5_11.l.r suffix5515 = some suffix5548 := by decide +kernel

private theorem ok_root_1_4_11_b14_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_2.r.l.v).add T3_1.r.r.v).add T4_4.r.r.v).add T5_11.l.l.v) T1_9.l.r T2_2.r.l T3_1.r.r T4_4.r.r T5_11.l.l suffix5548 = some suffix5576 := by decide +kernel

private theorem ok_root_1_4_11_b14_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_2.r.l.v).add T3_1.r.r.v).add T4_4.r.r.v).add T5_11.l.r.v) T1_9.l.r T2_2.r.l T3_1.r.r T4_4.r.r T5_11.l.r suffix5576 = some suffix5609 := by decide +kernel

private theorem ok_root_1_4_11_b14_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_2.r.r.v).add T3_1.r.l.v).add T4_4.r.l.v).add T5_11.l.l.v) T1_9.l.r T2_2.r.r T3_1.r.l T4_4.r.l T5_11.l.l suffix5609 = some suffix5610 := by decide +kernel

private theorem ok_root_1_4_11_b14_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_2.r.r.v).add T3_1.r.l.v).add T4_4.r.l.v).add T5_11.l.r.v) T1_9.l.r T2_2.r.r T3_1.r.l T4_4.r.l T5_11.l.r suffix5610 = some suffix5636 := by decide +kernel

private theorem ok_root_1_4_11_b14_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_2.r.r.v).add T3_1.r.l.v).add T4_4.r.r.v).add T5_11.l.l.v) T1_9.l.r T2_2.r.r T3_1.r.l T4_4.r.r T5_11.l.l suffix5636 = some suffix5637 := by decide +kernel

private theorem ok_root_1_4_11_b14_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_2.r.r.v).add T3_1.r.l.v).add T4_4.r.r.v).add T5_11.l.r.v) T1_9.l.r T2_2.r.r T3_1.r.l T4_4.r.r T5_11.l.r suffix5637 = some suffix5670 := by decide +kernel

private theorem ok_root_1_4_11_b14_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_2.r.r.v).add T3_1.r.r.v).add T4_4.r.l.v).add T5_11.l.l.v) T1_9.l.r T2_2.r.r T3_1.r.r T4_4.r.l T5_11.l.l suffix5670 = some suffix5671 := by decide +kernel

private theorem ok_root_1_4_11_b14_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_2.r.r.v).add T3_1.r.r.v).add T4_4.r.l.v).add T5_11.l.r.v) T1_9.l.r T2_2.r.r T3_1.r.r T4_4.r.l T5_11.l.r suffix5671 = some suffix5672 := by decide +kernel

private theorem ok_root_1_4_11_b14_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_2.r.r.v).add T3_1.r.r.v).add T4_4.r.r.v).add T5_11.l.l.v) T1_9.l.r T2_2.r.r T3_1.r.r T4_4.r.r T5_11.l.l suffix5672 = some suffix5673 := by decide +kernel

private theorem ok_root_1_4_11_b14_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_2.r.r.v).add T3_1.r.r.v).add T4_4.r.r.v).add T5_11.l.r.v) T1_9.l.r T2_2.r.r T3_1.r.r T4_4.r.r T5_11.l.r suffix5673 = some suffix5706 := by decide +kernel

private theorem ok_root_1_4_11_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_2.r.v).add T3_1.r.v).add T4_4.r.v).add T5_11.l.v) T1_9.l T2_2.r T3_1.r T4_4.r T5_11.l suffix4932 = some suffix5706 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_9.l T2_2.r T3_1.r T4_4.r T5_11.l suffix4933 = some suffix5706
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5359)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5196)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5065)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4999)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4966)
            · exact ok_root_1_4_11_b14_b0
            · exact ok_root_1_4_11_b14_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5032)
            · exact ok_root_1_4_11_b14_b2
            · exact ok_root_1_4_11_b14_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5131)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5098)
            · exact ok_root_1_4_11_b14_b4
            · exact ok_root_1_4_11_b14_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5163)
            · exact ok_root_1_4_11_b14_b6
            · exact ok_root_1_4_11_b14_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5324)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5261)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5229)
            · exact ok_root_1_4_11_b14_b8
            · exact ok_root_1_4_11_b14_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5291)
            · exact ok_root_1_4_11_b14_b10
            · exact ok_root_1_4_11_b14_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5326)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5325)
            · exact ok_root_1_4_11_b14_b12
            · exact ok_root_1_4_11_b14_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5327)
            · exact ok_root_1_4_11_b14_b14
            · exact ok_root_1_4_11_b14_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5609)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5491)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5425)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5392)
            · exact ok_root_1_4_11_b14_b16
            · exact ok_root_1_4_11_b14_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5458)
            · exact ok_root_1_4_11_b14_b18
            · exact ok_root_1_4_11_b14_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5548)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5515)
            · exact ok_root_1_4_11_b14_b20
            · exact ok_root_1_4_11_b14_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5576)
            · exact ok_root_1_4_11_b14_b22
            · exact ok_root_1_4_11_b14_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5670)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5636)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5610)
            · exact ok_root_1_4_11_b14_b24
            · exact ok_root_1_4_11_b14_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5637)
            · exact ok_root_1_4_11_b14_b26
            · exact ok_root_1_4_11_b14_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5672)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5671)
            · exact ok_root_1_4_11_b14_b28
            · exact ok_root_1_4_11_b14_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5673)
            · exact ok_root_1_4_11_b14_b30
            · exact ok_root_1_4_11_b14_b31

private theorem ok_root_1_4_11_b15_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.r.l.v).add T3_1.r.l.v).add T4_4.r.l.v).add T5_11.r.l.v) T1_9.l.l T2_2.r.l T3_1.r.l T4_4.r.l T5_11.r.l suffix5707 = some suffix5740 := by decide +kernel

private theorem ok_root_1_4_11_b15_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.r.l.v).add T3_1.r.l.v).add T4_4.r.l.v).add T5_11.r.r.v) T1_9.l.l T2_2.r.l T3_1.r.l T4_4.r.l T5_11.r.r suffix5740 = some suffix5759 := by decide +kernel

private theorem ok_root_1_4_11_b15_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.r.l.v).add T3_1.r.l.v).add T4_4.r.r.v).add T5_11.r.l.v) T1_9.l.l T2_2.r.l T3_1.r.l T4_4.r.r T5_11.r.l suffix5759 = some suffix5792 := by decide +kernel

private theorem ok_root_1_4_11_b15_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.r.l.v).add T3_1.r.l.v).add T4_4.r.r.v).add T5_11.r.r.v) T1_9.l.l T2_2.r.l T3_1.r.l T4_4.r.r T5_11.r.r suffix5792 = some suffix5813 := by decide +kernel

private theorem ok_root_1_4_11_b15_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.r.l.v).add T3_1.r.r.v).add T4_4.r.l.v).add T5_11.r.l.v) T1_9.l.l T2_2.r.l T3_1.r.r T4_4.r.l T5_11.r.l suffix5813 = some suffix5846 := by decide +kernel

private theorem ok_root_1_4_11_b15_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.r.l.v).add T3_1.r.r.v).add T4_4.r.l.v).add T5_11.r.r.v) T1_9.l.l T2_2.r.l T3_1.r.r T4_4.r.l T5_11.r.r suffix5846 = some suffix5869 := by decide +kernel

private theorem ok_root_1_4_11_b15_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.r.l.v).add T3_1.r.r.v).add T4_4.r.r.v).add T5_11.r.l.v) T1_9.l.l T2_2.r.l T3_1.r.r T4_4.r.r T5_11.r.l suffix5869 = some suffix5902 := by decide +kernel

private theorem ok_root_1_4_11_b15_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.r.l.v).add T3_1.r.r.v).add T4_4.r.r.v).add T5_11.r.r.v) T1_9.l.l T2_2.r.l T3_1.r.r T4_4.r.r T5_11.r.r suffix5902 = some suffix5931 := by decide +kernel

private theorem ok_root_1_4_11_b15_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.r.r.v).add T3_1.r.l.v).add T4_4.r.l.v).add T5_11.r.l.v) T1_9.l.l T2_2.r.r T3_1.r.l T4_4.r.l T5_11.r.l suffix5931 = some suffix5949 := by decide +kernel

private theorem ok_root_1_4_11_b15_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.r.r.v).add T3_1.r.l.v).add T4_4.r.l.v).add T5_11.r.r.v) T1_9.l.l T2_2.r.r T3_1.r.l T4_4.r.l T5_11.r.r suffix5949 = some suffix5950 := by decide +kernel

private theorem ok_root_1_4_11_b15_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.r.r.v).add T3_1.r.l.v).add T4_4.r.r.v).add T5_11.r.l.v) T1_9.l.l T2_2.r.r T3_1.r.l T4_4.r.r T5_11.r.l suffix5950 = some suffix5976 := by decide +kernel

private theorem ok_root_1_4_11_b15_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.r.r.v).add T3_1.r.l.v).add T4_4.r.r.v).add T5_11.r.r.v) T1_9.l.l T2_2.r.r T3_1.r.l T4_4.r.r T5_11.r.r suffix5976 = some suffix5979 := by decide +kernel

private theorem ok_root_1_4_11_b15_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.r.r.v).add T3_1.r.r.v).add T4_4.r.l.v).add T5_11.r.l.v) T1_9.l.l T2_2.r.r T3_1.r.r T4_4.r.l T5_11.r.l suffix5979 = some suffix5980 := by decide +kernel

private theorem ok_root_1_4_11_b15_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.r.r.v).add T3_1.r.r.v).add T4_4.r.l.v).add T5_11.r.r.v) T1_9.l.l T2_2.r.r T3_1.r.r T4_4.r.l T5_11.r.r suffix5980 = some suffix5981 := by decide +kernel

private theorem ok_root_1_4_11_b15_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.r.r.v).add T3_1.r.r.v).add T4_4.r.r.v).add T5_11.r.l.v) T1_9.l.l T2_2.r.r T3_1.r.r T4_4.r.r T5_11.r.l suffix5981 = some suffix6010 := by decide +kernel

private theorem ok_root_1_4_11_b15_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.r.r.v).add T3_1.r.r.v).add T4_4.r.r.v).add T5_11.r.r.v) T1_9.l.l T2_2.r.r T3_1.r.r T4_4.r.r T5_11.r.r suffix6010 = some suffix6011 := by decide +kernel

private theorem ok_root_1_4_11_b15_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_2.r.l.v).add T3_1.r.l.v).add T4_4.r.l.v).add T5_11.r.l.v) T1_9.l.r T2_2.r.l T3_1.r.l T4_4.r.l T5_11.r.l suffix6011 = some suffix6041 := by decide +kernel

private theorem ok_root_1_4_11_b15_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_2.r.l.v).add T3_1.r.l.v).add T4_4.r.l.v).add T5_11.r.r.v) T1_9.l.r T2_2.r.l T3_1.r.l T4_4.r.l T5_11.r.r suffix6041 = some suffix6057 := by decide +kernel

private theorem ok_root_1_4_11_b15_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_2.r.l.v).add T3_1.r.l.v).add T4_4.r.r.v).add T5_11.r.l.v) T1_9.l.r T2_2.r.l T3_1.r.l T4_4.r.r T5_11.r.l suffix6057 = some suffix6090 := by decide +kernel

private theorem ok_root_1_4_11_b15_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_2.r.l.v).add T3_1.r.l.v).add T4_4.r.r.v).add T5_11.r.r.v) T1_9.l.r T2_2.r.l T3_1.r.l T4_4.r.r T5_11.r.r suffix6090 = some suffix6121 := by decide +kernel

private theorem ok_root_1_4_11_b15_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_2.r.l.v).add T3_1.r.r.v).add T4_4.r.l.v).add T5_11.r.l.v) T1_9.l.r T2_2.r.l T3_1.r.r T4_4.r.l T5_11.r.l suffix6121 = some suffix6154 := by decide +kernel

private theorem ok_root_1_4_11_b15_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_2.r.l.v).add T3_1.r.r.v).add T4_4.r.l.v).add T5_11.r.r.v) T1_9.l.r T2_2.r.l T3_1.r.r T4_4.r.l T5_11.r.r suffix6154 = some suffix6155 := by decide +kernel

private theorem ok_root_1_4_11_b15_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_2.r.l.v).add T3_1.r.r.v).add T4_4.r.r.v).add T5_11.r.l.v) T1_9.l.r T2_2.r.l T3_1.r.r T4_4.r.r T5_11.r.l suffix6155 = some suffix6188 := by decide +kernel

private theorem ok_root_1_4_11_b15_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_2.r.l.v).add T3_1.r.r.v).add T4_4.r.r.v).add T5_11.r.r.v) T1_9.l.r T2_2.r.l T3_1.r.r T4_4.r.r T5_11.r.r suffix6188 = some suffix6221 := by decide +kernel

private theorem ok_root_1_4_11_b15_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_2.r.r.v).add T3_1.r.l.v).add T4_4.r.l.v).add T5_11.r.l.v) T1_9.l.r T2_2.r.r T3_1.r.l T4_4.r.l T5_11.r.l suffix6221 = some suffix6232 := by decide +kernel

private theorem ok_root_1_4_11_b15_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_2.r.r.v).add T3_1.r.l.v).add T4_4.r.l.v).add T5_11.r.r.v) T1_9.l.r T2_2.r.r T3_1.r.l T4_4.r.l T5_11.r.r suffix6232 = some suffix6233 := by decide +kernel

private theorem ok_root_1_4_11_b15_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_2.r.r.v).add T3_1.r.l.v).add T4_4.r.r.v).add T5_11.r.l.v) T1_9.l.r T2_2.r.r T3_1.r.l T4_4.r.r T5_11.r.l suffix6233 = some suffix6263 := by decide +kernel

private theorem ok_root_1_4_11_b15_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_2.r.r.v).add T3_1.r.l.v).add T4_4.r.r.v).add T5_11.r.r.v) T1_9.l.r T2_2.r.r T3_1.r.l T4_4.r.r T5_11.r.r suffix6263 = some suffix6275 := by decide +kernel

private theorem ok_root_1_4_11_b15_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_2.r.r.v).add T3_1.r.r.v).add T4_4.r.l.v).add T5_11.r.l.v) T1_9.l.r T2_2.r.r T3_1.r.r T4_4.r.l T5_11.r.l suffix6275 = some suffix6276 := by decide +kernel

private theorem ok_root_1_4_11_b15_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_2.r.r.v).add T3_1.r.r.v).add T4_4.r.l.v).add T5_11.r.r.v) T1_9.l.r T2_2.r.r T3_1.r.r T4_4.r.l T5_11.r.r suffix6276 = some suffix6277 := by decide +kernel

private theorem ok_root_1_4_11_b15_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_2.r.r.v).add T3_1.r.r.v).add T4_4.r.r.v).add T5_11.r.l.v) T1_9.l.r T2_2.r.r T3_1.r.r T4_4.r.r T5_11.r.l suffix6277 = some suffix6310 := by decide +kernel

private theorem ok_root_1_4_11_b15_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_2.r.r.v).add T3_1.r.r.v).add T4_4.r.r.v).add T5_11.r.r.v) T1_9.l.r T2_2.r.r T3_1.r.r T4_4.r.r T5_11.r.r suffix6310 = some suffix6311 := by decide +kernel

private theorem ok_root_1_4_11_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_2.r.v).add T3_1.r.v).add T4_4.r.v).add T5_11.r.v) T1_9.l T2_2.r T3_1.r T4_4.r T5_11.r suffix5706 = some suffix6311 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_9.l T2_2.r T3_1.r T4_4.r T5_11.r suffix5707 = some suffix6311
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6011)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5931)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5813)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5759)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5740)
            · exact ok_root_1_4_11_b15_b0
            · exact ok_root_1_4_11_b15_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5792)
            · exact ok_root_1_4_11_b15_b2
            · exact ok_root_1_4_11_b15_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5869)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5846)
            · exact ok_root_1_4_11_b15_b4
            · exact ok_root_1_4_11_b15_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5902)
            · exact ok_root_1_4_11_b15_b6
            · exact ok_root_1_4_11_b15_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5979)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5950)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5949)
            · exact ok_root_1_4_11_b15_b8
            · exact ok_root_1_4_11_b15_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5976)
            · exact ok_root_1_4_11_b15_b10
            · exact ok_root_1_4_11_b15_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5981)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5980)
            · exact ok_root_1_4_11_b15_b12
            · exact ok_root_1_4_11_b15_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6010)
            · exact ok_root_1_4_11_b15_b14
            · exact ok_root_1_4_11_b15_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6221)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6121)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6057)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6041)
            · exact ok_root_1_4_11_b15_b16
            · exact ok_root_1_4_11_b15_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6090)
            · exact ok_root_1_4_11_b15_b18
            · exact ok_root_1_4_11_b15_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6155)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6154)
            · exact ok_root_1_4_11_b15_b20
            · exact ok_root_1_4_11_b15_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6188)
            · exact ok_root_1_4_11_b15_b22
            · exact ok_root_1_4_11_b15_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6275)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6233)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6232)
            · exact ok_root_1_4_11_b15_b24
            · exact ok_root_1_4_11_b15_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6263)
            · exact ok_root_1_4_11_b15_b26
            · exact ok_root_1_4_11_b15_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6277)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6276)
            · exact ok_root_1_4_11_b15_b28
            · exact ok_root_1_4_11_b15_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6310)
            · exact ok_root_1_4_11_b15_b30
            · exact ok_root_1_4_11_b15_b31

private theorem ok_root_1_4_11_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_2.l.v).add T3_1.l.v).add T4_4.l.v).add T5_11.l.v) T1_9.r T2_2.l T3_1.l T4_4.l T5_11.l suffix6311 = some suffix6312 := by decide +kernel

private theorem ok_root_1_4_11_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_2.l.v).add T3_1.l.v).add T4_4.l.v).add T5_11.r.v) T1_9.r T2_2.l T3_1.l T4_4.l T5_11.r suffix6312 = some suffix6313 := by decide +kernel

private theorem ok_root_1_4_11_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_2.l.v).add T3_1.l.v).add T4_4.r.v).add T5_11.l.v) T1_9.r T2_2.l T3_1.l T4_4.r T5_11.l suffix6313 = some suffix6323 := by decide +kernel

private theorem ok_root_1_4_11_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_2.l.v).add T3_1.l.v).add T4_4.r.v).add T5_11.r.v) T1_9.r T2_2.l T3_1.l T4_4.r T5_11.r suffix6323 = some suffix6332 := by decide +kernel

private theorem ok_root_1_4_11_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_2.l.v).add T3_1.r.v).add T4_4.l.v).add T5_11.l.v) T1_9.r T2_2.l T3_1.r T4_4.l T5_11.l suffix6332 = some suffix6333 := by decide +kernel

private theorem ok_root_1_4_11_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_2.l.v).add T3_1.r.v).add T4_4.l.v).add T5_11.r.v) T1_9.r T2_2.l T3_1.r T4_4.l T5_11.r suffix6333 = some suffix6334 := by decide +kernel

private theorem ok_root_1_4_11_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_2.l.v).add T3_1.r.v).add T4_4.r.v).add T5_11.l.v) T1_9.r T2_2.l T3_1.r T4_4.r T5_11.l suffix6334 = some suffix6413 := by decide +kernel

private theorem ok_root_1_4_11_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_2.l.v).add T3_1.r.v).add T4_4.r.v).add T5_11.r.v) T1_9.r T2_2.l T3_1.r T4_4.r T5_11.r suffix6413 = some suffix6522 := by decide +kernel

private theorem ok_root_1_4_11_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_2.r.v).add T3_1.l.v).add T4_4.l.v).add T5_11.l.v) T1_9.r T2_2.r T3_1.l T4_4.l T5_11.l suffix6522 = some suffix6523 := by decide +kernel

private theorem ok_root_1_4_11_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_2.r.v).add T3_1.l.v).add T4_4.l.v).add T5_11.r.v) T1_9.r T2_2.r T3_1.l T4_4.l T5_11.r suffix6523 = some suffix6523 := by decide +kernel

private theorem ok_root_1_4_11_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_2.r.v).add T3_1.l.v).add T4_4.r.v).add T5_11.l.v) T1_9.r T2_2.r T3_1.l T4_4.r T5_11.l suffix6523 = some suffix6533 := by decide +kernel

private theorem ok_root_1_4_11_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_2.r.v).add T3_1.l.v).add T4_4.r.v).add T5_11.r.v) T1_9.r T2_2.r T3_1.l T4_4.r T5_11.r suffix6533 = some suffix6538 := by decide +kernel

private theorem ok_root_1_4_11_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_2.r.v).add T3_1.r.v).add T4_4.l.v).add T5_11.l.v) T1_9.r T2_2.r T3_1.r T4_4.l T5_11.l suffix6538 = some suffix6539 := by decide +kernel

private theorem ok_root_1_4_11_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_2.r.v).add T3_1.r.v).add T4_4.l.v).add T5_11.r.v) T1_9.r T2_2.r T3_1.r T4_4.l T5_11.r suffix6539 = some suffix6540 := by decide +kernel

private theorem ok_root_1_4_11_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_2.r.v).add T3_1.r.v).add T4_4.r.v).add T5_11.l.v) T1_9.r T2_2.r T3_1.r T4_4.r T5_11.l suffix6540 = some suffix6642 := by decide +kernel

private theorem ok_root_1_4_11_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_2.r.v).add T3_1.r.v).add T4_4.r.v).add T5_11.r.v) T1_9.r T2_2.r T3_1.r T4_4.r T5_11.r suffix6642 = some suffix6743 := by decide +kernel

private theorem ok_root_1_4_11 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_9.v).add T2_2.v).add T3_1.v).add T4_4.v).add T5_11.v) T1_9 T2_2 T3_1 T4_4 T5_11 suffix857 = some suffix6743 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_9 T2_2 T3_1 T4_4 T5_11 suffix858 = some suffix6743
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6311)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4231)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1919)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1087)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1015)
            · exact ok_root_1_4_11_b0
            · exact ok_root_1_4_11_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1602)
            · exact ok_root_1_4_11_b2
            · exact ok_root_1_4_11_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2380)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2194)
            · exact ok_root_1_4_11_b4
            · exact ok_root_1_4_11_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3326)
            · exact ok_root_1_4_11_b6
            · exact ok_root_1_4_11_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4765)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4319)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4306)
            · exact ok_root_1_4_11_b8
            · exact ok_root_1_4_11_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4639)
            · exact ok_root_1_4_11_b10
            · exact ok_root_1_4_11_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4932)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4885)
            · exact ok_root_1_4_11_b12
            · exact ok_root_1_4_11_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5706)
            · exact ok_root_1_4_11_b14
            · exact ok_root_1_4_11_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6522)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6332)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6313)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6312)
            · exact ok_root_1_4_11_b16
            · exact ok_root_1_4_11_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6323)
            · exact ok_root_1_4_11_b18
            · exact ok_root_1_4_11_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6334)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6333)
            · exact ok_root_1_4_11_b20
            · exact ok_root_1_4_11_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6413)
            · exact ok_root_1_4_11_b22
            · exact ok_root_1_4_11_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6538)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6523)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6523)
            · exact ok_root_1_4_11_b24
            · exact ok_root_1_4_11_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6533)
            · exact ok_root_1_4_11_b26
            · exact ok_root_1_4_11_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6540)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6539)
            · exact ok_root_1_4_11_b28
            · exact ok_root_1_4_11_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6642)
            · exact ok_root_1_4_11_b30
            · exact ok_root_1_4_11_b31

private theorem ok_root_1_4 : run_root_1 T4_4 suffix49 = some suffix6743 := by
  have h12 : allH [] run_root_1_4 suffix6743 = some suffix6743 := rfl
  have h11 := prepend (f := run_root_1_4) ok_root_1_4_11 h12
  have h10 := prepend (f := run_root_1_4) ok_root_1_4_10 h11
  have h9 := prepend (f := run_root_1_4) ok_root_1_4_9 h10
  have h8 := prepend (f := run_root_1_4) ok_root_1_4_8 h9
  have h7 := prepend (f := run_root_1_4) ok_root_1_4_7 h8
  have h6 := prepend (f := run_root_1_4) ok_root_1_4_6 h7
  have h5 := prepend (f := run_root_1_4) ok_root_1_4_5 h6
  have h4 := prepend (f := run_root_1_4) ok_root_1_4_4 h5
  have h3 := prepend (f := run_root_1_4) ok_root_1_4_3 h4
  have h2 := prepend (f := run_root_1_4) ok_root_1_4_2 h3
  have h1 := prepend (f := run_root_1_4) ok_root_1_4_1 h2
  have h0 := prepend (f := run_root_1_4) ok_root_1_4_0 h1
  exact h0

private noncomputable def run_root_1_5 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_9.v).add T2_2.v).add T3_1.v).add T4_5.v).add v.v) T1_9 T2_2 T3_1 T4_5 v

private theorem ok_root_1_5_0 : run_root_1_5 T5_0 suffix6743 = some suffix6799 := by decide +kernel

private theorem ok_root_1_5_1 : run_root_1_5 T5_1 suffix6799 = some suffix6799 := by decide +kernel

private theorem ok_root_1_5_2 : run_root_1_5 T5_2 suffix6799 = some suffix6799 := by decide +kernel

private theorem ok_root_1_5_3 : run_root_1_5 T5_3 suffix6799 = some suffix6799 := by decide +kernel

private theorem ok_root_1_5_4 : run_root_1_5 T5_4 suffix6799 = some suffix6799 := by decide +kernel

private theorem ok_root_1_5_5 : run_root_1_5 T5_5 suffix6799 = some suffix6799 := by decide +kernel

private theorem ok_root_1_5_6 : run_root_1_5 T5_6 suffix6799 = some suffix6799 := by decide +kernel

private theorem ok_root_1_5_7 : run_root_1_5 T5_7 suffix6799 = some suffix6799 := by decide +kernel

private theorem ok_root_1_5_8 : run_root_1_5 T5_8 suffix6799 = some suffix6799 := by decide +kernel

private theorem ok_root_1_5_9 : run_root_1_5 T5_9 suffix6799 = some suffix6799 := by decide +kernel

private theorem ok_root_1_5_10 : run_root_1_5 T5_10 suffix6799 = some suffix6826 := by decide +kernel

private theorem ok_root_1_5_11_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_2.l.v).add T3_1.l.v).add T4_5.l.v).add T5_11.l.v) T1_9.l T2_2.l T3_1.l T4_5.l T5_11.l suffix6827 = some suffix6940 := by decide +kernel

private theorem ok_root_1_5_11_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_2.l.v).add T3_1.l.v).add T4_5.l.v).add T5_11.r.v) T1_9.l T2_2.l T3_1.l T4_5.l T5_11.r suffix6940 = some suffix6995 := by decide +kernel

private theorem ok_root_1_5_11_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_2.l.v).add T3_1.l.v).add T4_5.r.v).add T5_11.l.v) T1_9.l T2_2.l T3_1.l T4_5.r T5_11.l suffix6995 = some suffix6996 := by decide +kernel

private theorem ok_root_1_5_11_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_2.l.v).add T3_1.l.v).add T4_5.r.v).add T5_11.r.v) T1_9.l T2_2.l T3_1.l T4_5.r T5_11.r suffix6996 = some suffix6996 := by decide +kernel

private theorem ok_root_1_5_11_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_2.l.v).add T3_1.r.v).add T4_5.l.v).add T5_11.l.v) T1_9.l T2_2.l T3_1.r T4_5.l T5_11.l suffix6996 = some suffix7242 := by decide +kernel

private theorem ok_root_1_5_11_b5_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.l.l.v).add T3_1.r.l.v).add T4_5.l.l.v).add T5_11.r.l.v) T1_9.l.l T2_2.l.l T3_1.r.l T4_5.l.l T5_11.r.l suffix7243 = some suffix7263 := by decide +kernel

private theorem ok_root_1_5_11_b5_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.l.l.v).add T3_1.r.l.v).add T4_5.l.l.v).add T5_11.r.r.v) T1_9.l.l T2_2.l.l T3_1.r.l T4_5.l.l T5_11.r.r suffix7263 = some suffix7264 := by decide +kernel

private theorem ok_root_1_5_11_b5_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.l.l.v).add T3_1.r.l.v).add T4_5.l.r.v).add T5_11.r.l.v) T1_9.l.l T2_2.l.l T3_1.r.l T4_5.l.r T5_11.r.l suffix7264 = some suffix7264 := by decide +kernel

private theorem ok_root_1_5_11_b5_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.l.l.v).add T3_1.r.l.v).add T4_5.l.r.v).add T5_11.r.r.v) T1_9.l.l T2_2.l.l T3_1.r.l T4_5.l.r T5_11.r.r suffix7264 = some suffix7264 := by decide +kernel

private theorem ok_root_1_5_11_b5_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.l.l.v).add T3_1.r.r.v).add T4_5.l.l.v).add T5_11.r.l.v) T1_9.l.l T2_2.l.l T3_1.r.r T4_5.l.l T5_11.r.l suffix7264 = some suffix7265 := by decide +kernel

private theorem ok_root_1_5_11_b5_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.l.l.v).add T3_1.r.r.v).add T4_5.l.l.v).add T5_11.r.r.v) T1_9.l.l T2_2.l.l T3_1.r.r T4_5.l.l T5_11.r.r suffix7265 = some suffix7266 := by decide +kernel

private theorem ok_root_1_5_11_b5_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.l.l.v).add T3_1.r.r.v).add T4_5.l.r.v).add T5_11.r.l.v) T1_9.l.l T2_2.l.l T3_1.r.r T4_5.l.r T5_11.r.l suffix7266 = some suffix7266 := by decide +kernel

private theorem ok_root_1_5_11_b5_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.l.l.v).add T3_1.r.r.v).add T4_5.l.r.v).add T5_11.r.r.v) T1_9.l.l T2_2.l.l T3_1.r.r T4_5.l.r T5_11.r.r suffix7266 = some suffix7266 := by decide +kernel

private theorem ok_root_1_5_11_b5_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.l.r.v).add T3_1.r.l.v).add T4_5.l.l.v).add T5_11.r.l.v) T1_9.l.l T2_2.l.r T3_1.r.l T4_5.l.l T5_11.r.l suffix7266 = some suffix7297 := by decide +kernel

private theorem ok_root_1_5_11_b5_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.l.r.v).add T3_1.r.l.v).add T4_5.l.l.v).add T5_11.r.r.v) T1_9.l.l T2_2.l.r T3_1.r.l T4_5.l.l T5_11.r.r suffix7297 = some suffix7308 := by decide +kernel

private theorem ok_root_1_5_11_b5_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.l.r.v).add T3_1.r.l.v).add T4_5.l.r.v).add T5_11.r.l.v) T1_9.l.l T2_2.l.r T3_1.r.l T4_5.l.r T5_11.r.l suffix7308 = some suffix7309 := by decide +kernel

private theorem ok_root_1_5_11_b5_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.l.r.v).add T3_1.r.l.v).add T4_5.l.r.v).add T5_11.r.r.v) T1_9.l.l T2_2.l.r T3_1.r.l T4_5.l.r T5_11.r.r suffix7309 = some suffix7309 := by decide +kernel

private theorem ok_root_1_5_11_b5_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.l.r.v).add T3_1.r.r.v).add T4_5.l.l.v).add T5_11.r.l.v) T1_9.l.l T2_2.l.r T3_1.r.r T4_5.l.l T5_11.r.l suffix7309 = some suffix7340 := by decide +kernel

private theorem ok_root_1_5_11_b5_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.l.r.v).add T3_1.r.r.v).add T4_5.l.l.v).add T5_11.r.r.v) T1_9.l.l T2_2.l.r T3_1.r.r T4_5.l.l T5_11.r.r suffix7340 = some suffix7341 := by decide +kernel

private theorem ok_root_1_5_11_b5_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.l.r.v).add T3_1.r.r.v).add T4_5.l.r.v).add T5_11.r.l.v) T1_9.l.l T2_2.l.r T3_1.r.r T4_5.l.r T5_11.r.l suffix7341 = some suffix7342 := by decide +kernel

private theorem ok_root_1_5_11_b5_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.l.r.v).add T3_1.r.r.v).add T4_5.l.r.v).add T5_11.r.r.v) T1_9.l.l T2_2.l.r T3_1.r.r T4_5.l.r T5_11.r.r suffix7342 = some suffix7343 := by decide +kernel

private theorem ok_root_1_5_11_b5_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_2.l.l.v).add T3_1.r.l.v).add T4_5.l.l.v).add T5_11.r.l.v) T1_9.l.r T2_2.l.l T3_1.r.l T4_5.l.l T5_11.r.l suffix7343 = some suffix7368 := by decide +kernel

private theorem ok_root_1_5_11_b5_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_2.l.l.v).add T3_1.r.l.v).add T4_5.l.l.v).add T5_11.r.r.v) T1_9.l.r T2_2.l.l T3_1.r.l T4_5.l.l T5_11.r.r suffix7368 = some suffix7369 := by decide +kernel

private theorem ok_root_1_5_11_b5_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_2.l.l.v).add T3_1.r.l.v).add T4_5.l.r.v).add T5_11.r.l.v) T1_9.l.r T2_2.l.l T3_1.r.l T4_5.l.r T5_11.r.l suffix7369 = some suffix7370 := by decide +kernel

private theorem ok_root_1_5_11_b5_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_2.l.l.v).add T3_1.r.l.v).add T4_5.l.r.v).add T5_11.r.r.v) T1_9.l.r T2_2.l.l T3_1.r.l T4_5.l.r T5_11.r.r suffix7370 = some suffix7371 := by decide +kernel

private theorem ok_root_1_5_11_b5_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_2.l.l.v).add T3_1.r.r.v).add T4_5.l.l.v).add T5_11.r.l.v) T1_9.l.r T2_2.l.l T3_1.r.r T4_5.l.l T5_11.r.l suffix7371 = some suffix7395 := by decide +kernel

private theorem ok_root_1_5_11_b5_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_2.l.l.v).add T3_1.r.r.v).add T4_5.l.l.v).add T5_11.r.r.v) T1_9.l.r T2_2.l.l T3_1.r.r T4_5.l.l T5_11.r.r suffix7395 = some suffix7396 := by decide +kernel

private theorem ok_root_1_5_11_b5_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_2.l.l.v).add T3_1.r.r.v).add T4_5.l.r.v).add T5_11.r.l.v) T1_9.l.r T2_2.l.l T3_1.r.r T4_5.l.r T5_11.r.l suffix7396 = some suffix7397 := by decide +kernel

private theorem ok_root_1_5_11_b5_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_2.l.l.v).add T3_1.r.r.v).add T4_5.l.r.v).add T5_11.r.r.v) T1_9.l.r T2_2.l.l T3_1.r.r T4_5.l.r T5_11.r.r suffix7397 = some suffix7398 := by decide +kernel

private theorem ok_root_1_5_11_b5_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_2.l.r.v).add T3_1.r.l.v).add T4_5.l.l.v).add T5_11.r.l.v) T1_9.l.r T2_2.l.r T3_1.r.l T4_5.l.l T5_11.r.l suffix7398 = some suffix7431 := by decide +kernel

private theorem ok_root_1_5_11_b5_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_2.l.r.v).add T3_1.r.l.v).add T4_5.l.l.v).add T5_11.r.r.v) T1_9.l.r T2_2.l.r T3_1.r.l T4_5.l.l T5_11.r.r suffix7431 = some suffix7461 := by decide +kernel

private theorem ok_root_1_5_11_b5_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_2.l.r.v).add T3_1.r.l.v).add T4_5.l.r.v).add T5_11.r.l.v) T1_9.l.r T2_2.l.r T3_1.r.l T4_5.l.r T5_11.r.l suffix7461 = some suffix7477 := by decide +kernel

private theorem ok_root_1_5_11_b5_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_2.l.r.v).add T3_1.r.l.v).add T4_5.l.r.v).add T5_11.r.r.v) T1_9.l.r T2_2.l.r T3_1.r.l T4_5.l.r T5_11.r.r suffix7477 = some suffix7478 := by decide +kernel

private theorem ok_root_1_5_11_b5_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_2.l.r.v).add T3_1.r.r.v).add T4_5.l.l.v).add T5_11.r.l.v) T1_9.l.r T2_2.l.r T3_1.r.r T4_5.l.l T5_11.r.l suffix7478 = some suffix7511 := by decide +kernel

private theorem ok_root_1_5_11_b5_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_2.l.r.v).add T3_1.r.r.v).add T4_5.l.l.v).add T5_11.r.r.v) T1_9.l.r T2_2.l.r T3_1.r.r T4_5.l.l T5_11.r.r suffix7511 = some suffix7543 := by decide +kernel

private theorem ok_root_1_5_11_b5_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_2.l.r.v).add T3_1.r.r.v).add T4_5.l.r.v).add T5_11.r.l.v) T1_9.l.r T2_2.l.r T3_1.r.r T4_5.l.r T5_11.r.l suffix7543 = some suffix7544 := by decide +kernel

private theorem ok_root_1_5_11_b5_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_2.l.r.v).add T3_1.r.r.v).add T4_5.l.r.v).add T5_11.r.r.v) T1_9.l.r T2_2.l.r T3_1.r.r T4_5.l.r T5_11.r.r suffix7544 = some suffix7545 := by decide +kernel

private theorem ok_root_1_5_11_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_2.l.v).add T3_1.r.v).add T4_5.l.v).add T5_11.r.v) T1_9.l T2_2.l T3_1.r T4_5.l T5_11.r suffix7242 = some suffix7545 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_9.l T2_2.l T3_1.r T4_5.l T5_11.r suffix7243 = some suffix7545
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7343)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7266)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7264)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7264)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7263)
            · exact ok_root_1_5_11_b5_b0
            · exact ok_root_1_5_11_b5_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7264)
            · exact ok_root_1_5_11_b5_b2
            · exact ok_root_1_5_11_b5_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7266)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7265)
            · exact ok_root_1_5_11_b5_b4
            · exact ok_root_1_5_11_b5_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7266)
            · exact ok_root_1_5_11_b5_b6
            · exact ok_root_1_5_11_b5_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7309)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7308)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7297)
            · exact ok_root_1_5_11_b5_b8
            · exact ok_root_1_5_11_b5_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7309)
            · exact ok_root_1_5_11_b5_b10
            · exact ok_root_1_5_11_b5_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7341)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7340)
            · exact ok_root_1_5_11_b5_b12
            · exact ok_root_1_5_11_b5_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7342)
            · exact ok_root_1_5_11_b5_b14
            · exact ok_root_1_5_11_b5_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7398)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7371)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7369)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7368)
            · exact ok_root_1_5_11_b5_b16
            · exact ok_root_1_5_11_b5_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7370)
            · exact ok_root_1_5_11_b5_b18
            · exact ok_root_1_5_11_b5_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7396)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7395)
            · exact ok_root_1_5_11_b5_b20
            · exact ok_root_1_5_11_b5_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7397)
            · exact ok_root_1_5_11_b5_b22
            · exact ok_root_1_5_11_b5_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7478)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7461)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7431)
            · exact ok_root_1_5_11_b5_b24
            · exact ok_root_1_5_11_b5_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7477)
            · exact ok_root_1_5_11_b5_b26
            · exact ok_root_1_5_11_b5_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7543)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7511)
            · exact ok_root_1_5_11_b5_b28
            · exact ok_root_1_5_11_b5_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7544)
            · exact ok_root_1_5_11_b5_b30
            · exact ok_root_1_5_11_b5_b31

private theorem ok_root_1_5_11_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_2.l.v).add T3_1.r.v).add T4_5.r.v).add T5_11.l.v) T1_9.l T2_2.l T3_1.r T4_5.r T5_11.l suffix7545 = some suffix7546 := by decide +kernel

private theorem ok_root_1_5_11_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_2.l.v).add T3_1.r.v).add T4_5.r.v).add T5_11.r.v) T1_9.l T2_2.l T3_1.r T4_5.r T5_11.r suffix7546 = some suffix7547 := by decide +kernel

private theorem ok_root_1_5_11_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_2.r.v).add T3_1.l.v).add T4_5.l.v).add T5_11.l.v) T1_9.l T2_2.r T3_1.l T4_5.l T5_11.l suffix7547 = some suffix7632 := by decide +kernel

private theorem ok_root_1_5_11_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_2.r.v).add T3_1.l.v).add T4_5.l.v).add T5_11.r.v) T1_9.l T2_2.r T3_1.l T4_5.l T5_11.r suffix7632 = some suffix7664 := by decide +kernel

private theorem ok_root_1_5_11_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_2.r.v).add T3_1.l.v).add T4_5.r.v).add T5_11.l.v) T1_9.l T2_2.r T3_1.l T4_5.r T5_11.l suffix7664 = some suffix7665 := by decide +kernel

private theorem ok_root_1_5_11_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_2.r.v).add T3_1.l.v).add T4_5.r.v).add T5_11.r.v) T1_9.l T2_2.r T3_1.l T4_5.r T5_11.r suffix7665 = some suffix7666 := by decide +kernel

private theorem ok_root_1_5_11_b12_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.r.l.v).add T3_1.r.l.v).add T4_5.l.l.v).add T5_11.l.l.v) T1_9.l.l T2_2.r.l T3_1.r.l T4_5.l.l T5_11.l.l suffix7667 = some suffix7696 := by decide +kernel

private theorem ok_root_1_5_11_b12_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.r.l.v).add T3_1.r.l.v).add T4_5.l.l.v).add T5_11.l.r.v) T1_9.l.l T2_2.r.l T3_1.r.l T4_5.l.l T5_11.l.r suffix7696 = some suffix7729 := by decide +kernel

private theorem ok_root_1_5_11_b12_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.r.l.v).add T3_1.r.l.v).add T4_5.l.r.v).add T5_11.l.l.v) T1_9.l.l T2_2.r.l T3_1.r.l T4_5.l.r T5_11.l.l suffix7729 = some suffix7730 := by decide +kernel

private theorem ok_root_1_5_11_b12_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.r.l.v).add T3_1.r.l.v).add T4_5.l.r.v).add T5_11.l.r.v) T1_9.l.l T2_2.r.l T3_1.r.l T4_5.l.r T5_11.l.r suffix7730 = some suffix7731 := by decide +kernel

private theorem ok_root_1_5_11_b12_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.r.l.v).add T3_1.r.r.v).add T4_5.l.l.v).add T5_11.l.l.v) T1_9.l.l T2_2.r.l T3_1.r.r T4_5.l.l T5_11.l.l suffix7731 = some suffix7732 := by decide +kernel

private theorem ok_root_1_5_11_b12_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.r.l.v).add T3_1.r.r.v).add T4_5.l.l.v).add T5_11.l.r.v) T1_9.l.l T2_2.r.l T3_1.r.r T4_5.l.l T5_11.l.r suffix7732 = some suffix7733 := by decide +kernel

private theorem ok_root_1_5_11_b12_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.r.l.v).add T3_1.r.r.v).add T4_5.l.r.v).add T5_11.l.l.v) T1_9.l.l T2_2.r.l T3_1.r.r T4_5.l.r T5_11.l.l suffix7733 = some suffix7734 := by decide +kernel

private theorem ok_root_1_5_11_b12_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.r.l.v).add T3_1.r.r.v).add T4_5.l.r.v).add T5_11.l.r.v) T1_9.l.l T2_2.r.l T3_1.r.r T4_5.l.r T5_11.l.r suffix7734 = some suffix7735 := by decide +kernel

private theorem ok_root_1_5_11_b12_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.r.r.v).add T3_1.r.l.v).add T4_5.l.l.v).add T5_11.l.l.v) T1_9.l.l T2_2.r.r T3_1.r.l T4_5.l.l T5_11.l.l suffix7735 = some suffix7736 := by decide +kernel

private theorem ok_root_1_5_11_b12_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.r.r.v).add T3_1.r.l.v).add T4_5.l.l.v).add T5_11.l.r.v) T1_9.l.l T2_2.r.r T3_1.r.l T4_5.l.l T5_11.l.r suffix7736 = some suffix7758 := by decide +kernel

private theorem ok_root_1_5_11_b12_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.r.r.v).add T3_1.r.l.v).add T4_5.l.r.v).add T5_11.l.l.v) T1_9.l.l T2_2.r.r T3_1.r.l T4_5.l.r T5_11.l.l suffix7758 = some suffix7759 := by decide +kernel

private theorem ok_root_1_5_11_b12_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.r.r.v).add T3_1.r.l.v).add T4_5.l.r.v).add T5_11.l.r.v) T1_9.l.l T2_2.r.r T3_1.r.l T4_5.l.r T5_11.l.r suffix7759 = some suffix7760 := by decide +kernel

private theorem ok_root_1_5_11_b12_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.r.r.v).add T3_1.r.r.v).add T4_5.l.l.v).add T5_11.l.l.v) T1_9.l.l T2_2.r.r T3_1.r.r T4_5.l.l T5_11.l.l suffix7760 = some suffix7761 := by decide +kernel

private theorem ok_root_1_5_11_b12_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.r.r.v).add T3_1.r.r.v).add T4_5.l.l.v).add T5_11.l.r.v) T1_9.l.l T2_2.r.r T3_1.r.r T4_5.l.l T5_11.l.r suffix7761 = some suffix7762 := by decide +kernel

private theorem ok_root_1_5_11_b12_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.r.r.v).add T3_1.r.r.v).add T4_5.l.r.v).add T5_11.l.l.v) T1_9.l.l T2_2.r.r T3_1.r.r T4_5.l.r T5_11.l.l suffix7762 = some suffix7762 := by decide +kernel

private theorem ok_root_1_5_11_b12_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.r.r.v).add T3_1.r.r.v).add T4_5.l.r.v).add T5_11.l.r.v) T1_9.l.l T2_2.r.r T3_1.r.r T4_5.l.r T5_11.l.r suffix7762 = some suffix7763 := by decide +kernel

private theorem ok_root_1_5_11_b12_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_2.r.l.v).add T3_1.r.l.v).add T4_5.l.l.v).add T5_11.l.l.v) T1_9.l.r T2_2.r.l T3_1.r.l T4_5.l.l T5_11.l.l suffix7763 = some suffix7792 := by decide +kernel

private theorem ok_root_1_5_11_b12_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_2.r.l.v).add T3_1.r.l.v).add T4_5.l.l.v).add T5_11.l.r.v) T1_9.l.r T2_2.r.l T3_1.r.l T4_5.l.l T5_11.l.r suffix7792 = some suffix7825 := by decide +kernel

private theorem ok_root_1_5_11_b12_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_2.r.l.v).add T3_1.r.l.v).add T4_5.l.r.v).add T5_11.l.l.v) T1_9.l.r T2_2.r.l T3_1.r.l T4_5.l.r T5_11.l.l suffix7825 = some suffix7826 := by decide +kernel

private theorem ok_root_1_5_11_b12_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_2.r.l.v).add T3_1.r.l.v).add T4_5.l.r.v).add T5_11.l.r.v) T1_9.l.r T2_2.r.l T3_1.r.l T4_5.l.r T5_11.l.r suffix7826 = some suffix7827 := by decide +kernel

private theorem ok_root_1_5_11_b12_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_2.r.l.v).add T3_1.r.r.v).add T4_5.l.l.v).add T5_11.l.l.v) T1_9.l.r T2_2.r.l T3_1.r.r T4_5.l.l T5_11.l.l suffix7827 = some suffix7842 := by decide +kernel

private theorem ok_root_1_5_11_b12_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_2.r.l.v).add T3_1.r.r.v).add T4_5.l.l.v).add T5_11.l.r.v) T1_9.l.r T2_2.r.l T3_1.r.r T4_5.l.l T5_11.l.r suffix7842 = some suffix7875 := by decide +kernel

private theorem ok_root_1_5_11_b12_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_2.r.l.v).add T3_1.r.r.v).add T4_5.l.r.v).add T5_11.l.l.v) T1_9.l.r T2_2.r.l T3_1.r.r T4_5.l.r T5_11.l.l suffix7875 = some suffix7876 := by decide +kernel

private theorem ok_root_1_5_11_b12_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_2.r.l.v).add T3_1.r.r.v).add T4_5.l.r.v).add T5_11.l.r.v) T1_9.l.r T2_2.r.l T3_1.r.r T4_5.l.r T5_11.l.r suffix7876 = some suffix7891 := by decide +kernel

private theorem ok_root_1_5_11_b12_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_2.r.r.v).add T3_1.r.l.v).add T4_5.l.l.v).add T5_11.l.l.v) T1_9.l.r T2_2.r.r T3_1.r.l T4_5.l.l T5_11.l.l suffix7891 = some suffix7892 := by decide +kernel

private theorem ok_root_1_5_11_b12_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_2.r.r.v).add T3_1.r.l.v).add T4_5.l.l.v).add T5_11.l.r.v) T1_9.l.r T2_2.r.r T3_1.r.l T4_5.l.l T5_11.l.r suffix7892 = some suffix7925 := by decide +kernel

private theorem ok_root_1_5_11_b12_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_2.r.r.v).add T3_1.r.l.v).add T4_5.l.r.v).add T5_11.l.l.v) T1_9.l.r T2_2.r.r T3_1.r.l T4_5.l.r T5_11.l.l suffix7925 = some suffix7926 := by decide +kernel

private theorem ok_root_1_5_11_b12_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_2.r.r.v).add T3_1.r.l.v).add T4_5.l.r.v).add T5_11.l.r.v) T1_9.l.r T2_2.r.r T3_1.r.l T4_5.l.r T5_11.l.r suffix7926 = some suffix7927 := by decide +kernel

private theorem ok_root_1_5_11_b12_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_2.r.r.v).add T3_1.r.r.v).add T4_5.l.l.v).add T5_11.l.l.v) T1_9.l.r T2_2.r.r T3_1.r.r T4_5.l.l T5_11.l.l suffix7927 = some suffix7928 := by decide +kernel

private theorem ok_root_1_5_11_b12_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_2.r.r.v).add T3_1.r.r.v).add T4_5.l.l.v).add T5_11.l.r.v) T1_9.l.r T2_2.r.r T3_1.r.r T4_5.l.l T5_11.l.r suffix7928 = some suffix7961 := by decide +kernel

private theorem ok_root_1_5_11_b12_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_2.r.r.v).add T3_1.r.r.v).add T4_5.l.r.v).add T5_11.l.l.v) T1_9.l.r T2_2.r.r T3_1.r.r T4_5.l.r T5_11.l.l suffix7961 = some suffix7962 := by decide +kernel

private theorem ok_root_1_5_11_b12_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_2.r.r.v).add T3_1.r.r.v).add T4_5.l.r.v).add T5_11.l.r.v) T1_9.l.r T2_2.r.r T3_1.r.r T4_5.l.r T5_11.l.r suffix7962 = some suffix7963 := by decide +kernel

private theorem ok_root_1_5_11_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_2.r.v).add T3_1.r.v).add T4_5.l.v).add T5_11.l.v) T1_9.l T2_2.r T3_1.r T4_5.l T5_11.l suffix7666 = some suffix7963 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_9.l T2_2.r T3_1.r T4_5.l T5_11.l suffix7667 = some suffix7963
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7763)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7735)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7731)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7729)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7696)
            · exact ok_root_1_5_11_b12_b0
            · exact ok_root_1_5_11_b12_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7730)
            · exact ok_root_1_5_11_b12_b2
            · exact ok_root_1_5_11_b12_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7733)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7732)
            · exact ok_root_1_5_11_b12_b4
            · exact ok_root_1_5_11_b12_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7734)
            · exact ok_root_1_5_11_b12_b6
            · exact ok_root_1_5_11_b12_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7760)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7758)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7736)
            · exact ok_root_1_5_11_b12_b8
            · exact ok_root_1_5_11_b12_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7759)
            · exact ok_root_1_5_11_b12_b10
            · exact ok_root_1_5_11_b12_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7762)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7761)
            · exact ok_root_1_5_11_b12_b12
            · exact ok_root_1_5_11_b12_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7762)
            · exact ok_root_1_5_11_b12_b14
            · exact ok_root_1_5_11_b12_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7891)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7827)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7825)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7792)
            · exact ok_root_1_5_11_b12_b16
            · exact ok_root_1_5_11_b12_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7826)
            · exact ok_root_1_5_11_b12_b18
            · exact ok_root_1_5_11_b12_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7875)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7842)
            · exact ok_root_1_5_11_b12_b20
            · exact ok_root_1_5_11_b12_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7876)
            · exact ok_root_1_5_11_b12_b22
            · exact ok_root_1_5_11_b12_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7927)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7925)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7892)
            · exact ok_root_1_5_11_b12_b24
            · exact ok_root_1_5_11_b12_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7926)
            · exact ok_root_1_5_11_b12_b26
            · exact ok_root_1_5_11_b12_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7961)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7928)
            · exact ok_root_1_5_11_b12_b28
            · exact ok_root_1_5_11_b12_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7962)
            · exact ok_root_1_5_11_b12_b30
            · exact ok_root_1_5_11_b12_b31

private theorem ok_root_1_5_11_b13_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.r.l.v).add T3_1.r.l.v).add T4_5.l.l.v).add T5_11.r.l.v) T1_9.l.l T2_2.r.l T3_1.r.l T4_5.l.l T5_11.r.l suffix7964 = some suffix7991 := by decide +kernel

private theorem ok_root_1_5_11_b13_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.r.l.v).add T3_1.r.l.v).add T4_5.l.l.v).add T5_11.r.r.v) T1_9.l.l T2_2.r.l T3_1.r.l T4_5.l.l T5_11.r.r suffix7991 = some suffix7995 := by decide +kernel

private theorem ok_root_1_5_11_b13_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.r.l.v).add T3_1.r.l.v).add T4_5.l.r.v).add T5_11.r.l.v) T1_9.l.l T2_2.r.l T3_1.r.l T4_5.l.r T5_11.r.l suffix7995 = some suffix7996 := by decide +kernel

private theorem ok_root_1_5_11_b13_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.r.l.v).add T3_1.r.l.v).add T4_5.l.r.v).add T5_11.r.r.v) T1_9.l.l T2_2.r.l T3_1.r.l T4_5.l.r T5_11.r.r suffix7996 = some suffix7996 := by decide +kernel

private theorem ok_root_1_5_11_b13_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.r.l.v).add T3_1.r.r.v).add T4_5.l.l.v).add T5_11.r.l.v) T1_9.l.l T2_2.r.l T3_1.r.r T4_5.l.l T5_11.r.l suffix7996 = some suffix7997 := by decide +kernel

private theorem ok_root_1_5_11_b13_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.r.l.v).add T3_1.r.r.v).add T4_5.l.l.v).add T5_11.r.r.v) T1_9.l.l T2_2.r.l T3_1.r.r T4_5.l.l T5_11.r.r suffix7997 = some suffix7998 := by decide +kernel

private theorem ok_root_1_5_11_b13_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.r.l.v).add T3_1.r.r.v).add T4_5.l.r.v).add T5_11.r.l.v) T1_9.l.l T2_2.r.l T3_1.r.r T4_5.l.r T5_11.r.l suffix7998 = some suffix7999 := by decide +kernel

private theorem ok_root_1_5_11_b13_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.r.l.v).add T3_1.r.r.v).add T4_5.l.r.v).add T5_11.r.r.v) T1_9.l.l T2_2.r.l T3_1.r.r T4_5.l.r T5_11.r.r suffix7999 = some suffix8000 := by decide +kernel

private theorem ok_root_1_5_11_b13_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.r.r.v).add T3_1.r.l.v).add T4_5.l.l.v).add T5_11.r.l.v) T1_9.l.l T2_2.r.r T3_1.r.l T4_5.l.l T5_11.r.l suffix8000 = some suffix8016 := by decide +kernel

private theorem ok_root_1_5_11_b13_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.r.r.v).add T3_1.r.l.v).add T4_5.l.l.v).add T5_11.r.r.v) T1_9.l.l T2_2.r.r T3_1.r.l T4_5.l.l T5_11.r.r suffix8016 = some suffix8017 := by decide +kernel

private theorem ok_root_1_5_11_b13_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.r.r.v).add T3_1.r.l.v).add T4_5.l.r.v).add T5_11.r.l.v) T1_9.l.l T2_2.r.r T3_1.r.l T4_5.l.r T5_11.r.l suffix8017 = some suffix8018 := by decide +kernel

private theorem ok_root_1_5_11_b13_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.r.r.v).add T3_1.r.l.v).add T4_5.l.r.v).add T5_11.r.r.v) T1_9.l.l T2_2.r.r T3_1.r.l T4_5.l.r T5_11.r.r suffix8018 = some suffix8018 := by decide +kernel

private theorem ok_root_1_5_11_b13_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.r.r.v).add T3_1.r.r.v).add T4_5.l.l.v).add T5_11.r.l.v) T1_9.l.l T2_2.r.r T3_1.r.r T4_5.l.l T5_11.r.l suffix8018 = some suffix8019 := by decide +kernel

private theorem ok_root_1_5_11_b13_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.r.r.v).add T3_1.r.r.v).add T4_5.l.l.v).add T5_11.r.r.v) T1_9.l.l T2_2.r.r T3_1.r.r T4_5.l.l T5_11.r.r suffix8019 = some suffix8020 := by decide +kernel

private theorem ok_root_1_5_11_b13_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.r.r.v).add T3_1.r.r.v).add T4_5.l.r.v).add T5_11.r.l.v) T1_9.l.l T2_2.r.r T3_1.r.r T4_5.l.r T5_11.r.l suffix8020 = some suffix8021 := by decide +kernel

private theorem ok_root_1_5_11_b13_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.r.r.v).add T3_1.r.r.v).add T4_5.l.r.v).add T5_11.r.r.v) T1_9.l.l T2_2.r.r T3_1.r.r T4_5.l.r T5_11.r.r suffix8021 = some suffix8022 := by decide +kernel

private theorem ok_root_1_5_11_b13_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_2.r.l.v).add T3_1.r.l.v).add T4_5.l.l.v).add T5_11.r.l.v) T1_9.l.r T2_2.r.l T3_1.r.l T4_5.l.l T5_11.r.l suffix8022 = some suffix8055 := by decide +kernel

private theorem ok_root_1_5_11_b13_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_2.r.l.v).add T3_1.r.l.v).add T4_5.l.l.v).add T5_11.r.r.v) T1_9.l.r T2_2.r.l T3_1.r.l T4_5.l.l T5_11.r.r suffix8055 = some suffix8078 := by decide +kernel

private theorem ok_root_1_5_11_b13_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_2.r.l.v).add T3_1.r.l.v).add T4_5.l.r.v).add T5_11.r.l.v) T1_9.l.r T2_2.r.l T3_1.r.l T4_5.l.r T5_11.r.l suffix8078 = some suffix8098 := by decide +kernel

private theorem ok_root_1_5_11_b13_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_2.r.l.v).add T3_1.r.l.v).add T4_5.l.r.v).add T5_11.r.r.v) T1_9.l.r T2_2.r.l T3_1.r.l T4_5.l.r T5_11.r.r suffix8098 = some suffix8101 := by decide +kernel

private theorem ok_root_1_5_11_b13_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_2.r.l.v).add T3_1.r.r.v).add T4_5.l.l.v).add T5_11.r.l.v) T1_9.l.r T2_2.r.l T3_1.r.r T4_5.l.l T5_11.r.l suffix8101 = some suffix8134 := by decide +kernel

private theorem ok_root_1_5_11_b13_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_2.r.l.v).add T3_1.r.r.v).add T4_5.l.l.v).add T5_11.r.r.v) T1_9.l.r T2_2.r.l T3_1.r.r T4_5.l.l T5_11.r.r suffix8134 = some suffix8167 := by decide +kernel

private theorem ok_root_1_5_11_b13_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_2.r.l.v).add T3_1.r.r.v).add T4_5.l.r.v).add T5_11.r.l.v) T1_9.l.r T2_2.r.l T3_1.r.r T4_5.l.r T5_11.r.l suffix8167 = some suffix8168 := by decide +kernel

private theorem ok_root_1_5_11_b13_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_2.r.l.v).add T3_1.r.r.v).add T4_5.l.r.v).add T5_11.r.r.v) T1_9.l.r T2_2.r.l T3_1.r.r T4_5.l.r T5_11.r.r suffix8168 = some suffix8169 := by decide +kernel

private theorem ok_root_1_5_11_b13_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_2.r.r.v).add T3_1.r.l.v).add T4_5.l.l.v).add T5_11.r.l.v) T1_9.l.r T2_2.r.r T3_1.r.l T4_5.l.l T5_11.r.l suffix8169 = some suffix8201 := by decide +kernel

private theorem ok_root_1_5_11_b13_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_2.r.r.v).add T3_1.r.l.v).add T4_5.l.l.v).add T5_11.r.r.v) T1_9.l.r T2_2.r.r T3_1.r.l T4_5.l.l T5_11.r.r suffix8201 = some suffix8215 := by decide +kernel

private theorem ok_root_1_5_11_b13_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_2.r.r.v).add T3_1.r.l.v).add T4_5.l.r.v).add T5_11.r.l.v) T1_9.l.r T2_2.r.r T3_1.r.l T4_5.l.r T5_11.r.l suffix8215 = some suffix8228 := by decide +kernel

private theorem ok_root_1_5_11_b13_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_2.r.r.v).add T3_1.r.l.v).add T4_5.l.r.v).add T5_11.r.r.v) T1_9.l.r T2_2.r.r T3_1.r.l T4_5.l.r T5_11.r.r suffix8228 = some suffix8229 := by decide +kernel

private theorem ok_root_1_5_11_b13_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_2.r.r.v).add T3_1.r.r.v).add T4_5.l.l.v).add T5_11.r.l.v) T1_9.l.r T2_2.r.r T3_1.r.r T4_5.l.l T5_11.r.l suffix8229 = some suffix8262 := by decide +kernel

private theorem ok_root_1_5_11_b13_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_2.r.r.v).add T3_1.r.r.v).add T4_5.l.l.v).add T5_11.r.r.v) T1_9.l.r T2_2.r.r T3_1.r.r T4_5.l.l T5_11.r.r suffix8262 = some suffix8291 := by decide +kernel

private theorem ok_root_1_5_11_b13_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_2.r.r.v).add T3_1.r.r.v).add T4_5.l.r.v).add T5_11.r.l.v) T1_9.l.r T2_2.r.r T3_1.r.r T4_5.l.r T5_11.r.l suffix8291 = some suffix8292 := by decide +kernel

private theorem ok_root_1_5_11_b13_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_2.r.r.v).add T3_1.r.r.v).add T4_5.l.r.v).add T5_11.r.r.v) T1_9.l.r T2_2.r.r T3_1.r.r T4_5.l.r T5_11.r.r suffix8292 = some suffix8293 := by decide +kernel

private theorem ok_root_1_5_11_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_2.r.v).add T3_1.r.v).add T4_5.l.v).add T5_11.r.v) T1_9.l T2_2.r T3_1.r T4_5.l T5_11.r suffix7963 = some suffix8293 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_9.l T2_2.r T3_1.r T4_5.l T5_11.r suffix7964 = some suffix8293
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8022)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8000)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7996)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7995)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7991)
            · exact ok_root_1_5_11_b13_b0
            · exact ok_root_1_5_11_b13_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7996)
            · exact ok_root_1_5_11_b13_b2
            · exact ok_root_1_5_11_b13_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7998)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7997)
            · exact ok_root_1_5_11_b13_b4
            · exact ok_root_1_5_11_b13_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7999)
            · exact ok_root_1_5_11_b13_b6
            · exact ok_root_1_5_11_b13_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8018)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8017)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8016)
            · exact ok_root_1_5_11_b13_b8
            · exact ok_root_1_5_11_b13_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8018)
            · exact ok_root_1_5_11_b13_b10
            · exact ok_root_1_5_11_b13_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8020)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8019)
            · exact ok_root_1_5_11_b13_b12
            · exact ok_root_1_5_11_b13_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8021)
            · exact ok_root_1_5_11_b13_b14
            · exact ok_root_1_5_11_b13_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8169)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8101)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8078)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8055)
            · exact ok_root_1_5_11_b13_b16
            · exact ok_root_1_5_11_b13_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8098)
            · exact ok_root_1_5_11_b13_b18
            · exact ok_root_1_5_11_b13_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8167)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8134)
            · exact ok_root_1_5_11_b13_b20
            · exact ok_root_1_5_11_b13_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8168)
            · exact ok_root_1_5_11_b13_b22
            · exact ok_root_1_5_11_b13_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8229)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8215)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8201)
            · exact ok_root_1_5_11_b13_b24
            · exact ok_root_1_5_11_b13_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8228)
            · exact ok_root_1_5_11_b13_b26
            · exact ok_root_1_5_11_b13_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8291)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8262)
            · exact ok_root_1_5_11_b13_b28
            · exact ok_root_1_5_11_b13_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8292)
            · exact ok_root_1_5_11_b13_b30
            · exact ok_root_1_5_11_b13_b31

private theorem ok_root_1_5_11_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_2.r.v).add T3_1.r.v).add T4_5.r.v).add T5_11.l.v) T1_9.l T2_2.r T3_1.r T4_5.r T5_11.l suffix8293 = some suffix8294 := by decide +kernel

private theorem ok_root_1_5_11_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_2.r.v).add T3_1.r.v).add T4_5.r.v).add T5_11.r.v) T1_9.l T2_2.r T3_1.r T4_5.r T5_11.r suffix8294 = some suffix8301 := by decide +kernel

private theorem ok_root_1_5_11_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_2.l.v).add T3_1.l.v).add T4_5.l.v).add T5_11.l.v) T1_9.r T2_2.l T3_1.l T4_5.l T5_11.l suffix8301 = some suffix8306 := by decide +kernel

private theorem ok_root_1_5_11_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_2.l.v).add T3_1.l.v).add T4_5.l.v).add T5_11.r.v) T1_9.r T2_2.l T3_1.l T4_5.l T5_11.r suffix8306 = some suffix8313 := by decide +kernel

private theorem ok_root_1_5_11_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_2.l.v).add T3_1.l.v).add T4_5.r.v).add T5_11.l.v) T1_9.r T2_2.l T3_1.l T4_5.r T5_11.l suffix8313 = some suffix8313 := by decide +kernel

private theorem ok_root_1_5_11_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_2.l.v).add T3_1.l.v).add T4_5.r.v).add T5_11.r.v) T1_9.r T2_2.l T3_1.l T4_5.r T5_11.r suffix8313 = some suffix8314 := by decide +kernel

private theorem ok_root_1_5_11_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_2.l.v).add T3_1.r.v).add T4_5.l.v).add T5_11.l.v) T1_9.r T2_2.l T3_1.r T4_5.l T5_11.l suffix8314 = some suffix8360 := by decide +kernel

private theorem ok_root_1_5_11_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_2.l.v).add T3_1.r.v).add T4_5.l.v).add T5_11.r.v) T1_9.r T2_2.l T3_1.r T4_5.l T5_11.r suffix8360 = some suffix8527 := by decide +kernel

private theorem ok_root_1_5_11_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_2.l.v).add T3_1.r.v).add T4_5.r.v).add T5_11.l.v) T1_9.r T2_2.l T3_1.r T4_5.r T5_11.l suffix8527 = some suffix8528 := by decide +kernel

private theorem ok_root_1_5_11_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_2.l.v).add T3_1.r.v).add T4_5.r.v).add T5_11.r.v) T1_9.r T2_2.l T3_1.r T4_5.r T5_11.r suffix8528 = some suffix8529 := by decide +kernel

private theorem ok_root_1_5_11_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_2.r.v).add T3_1.l.v).add T4_5.l.v).add T5_11.l.v) T1_9.r T2_2.r T3_1.l T4_5.l T5_11.l suffix8529 = some suffix8536 := by decide +kernel

private theorem ok_root_1_5_11_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_2.r.v).add T3_1.l.v).add T4_5.l.v).add T5_11.r.v) T1_9.r T2_2.r T3_1.l T4_5.l T5_11.r suffix8536 = some suffix8545 := by decide +kernel

private theorem ok_root_1_5_11_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_2.r.v).add T3_1.l.v).add T4_5.r.v).add T5_11.l.v) T1_9.r T2_2.r T3_1.l T4_5.r T5_11.l suffix8545 = some suffix8546 := by decide +kernel

private theorem ok_root_1_5_11_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_2.r.v).add T3_1.l.v).add T4_5.r.v).add T5_11.r.v) T1_9.r T2_2.r T3_1.l T4_5.r T5_11.r suffix8546 = some suffix8547 := by decide +kernel

private theorem ok_root_1_5_11_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_2.r.v).add T3_1.r.v).add T4_5.l.v).add T5_11.l.v) T1_9.r T2_2.r T3_1.r T4_5.l T5_11.l suffix8547 = some suffix8692 := by decide +kernel

private theorem ok_root_1_5_11_b29_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_2.r.l.v).add T3_1.r.l.v).add T4_5.l.l.v).add T5_11.r.l.v) T1_9.r.l T2_2.r.l T3_1.r.l T4_5.l.l T5_11.r.l suffix8693 = some suffix8726 := by decide +kernel

private theorem ok_root_1_5_11_b29_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_2.r.l.v).add T3_1.r.l.v).add T4_5.l.l.v).add T5_11.r.r.v) T1_9.r.l T2_2.r.l T3_1.r.l T4_5.l.l T5_11.r.r suffix8726 = some suffix8754 := by decide +kernel

private theorem ok_root_1_5_11_b29_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_2.r.l.v).add T3_1.r.l.v).add T4_5.l.r.v).add T5_11.r.l.v) T1_9.r.l T2_2.r.l T3_1.r.l T4_5.l.r T5_11.r.l suffix8754 = some suffix8778 := by decide +kernel

private theorem ok_root_1_5_11_b29_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_2.r.l.v).add T3_1.r.l.v).add T4_5.l.r.v).add T5_11.r.r.v) T1_9.r.l T2_2.r.l T3_1.r.l T4_5.l.r T5_11.r.r suffix8778 = some suffix8779 := by decide +kernel

private theorem ok_root_1_5_11_b29_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_2.r.l.v).add T3_1.r.r.v).add T4_5.l.l.v).add T5_11.r.l.v) T1_9.r.l T2_2.r.l T3_1.r.r T4_5.l.l T5_11.r.l suffix8779 = some suffix8812 := by decide +kernel

private theorem ok_root_1_5_11_b29_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_2.r.l.v).add T3_1.r.r.v).add T4_5.l.l.v).add T5_11.r.r.v) T1_9.r.l T2_2.r.l T3_1.r.r T4_5.l.l T5_11.r.r suffix8812 = some suffix8845 := by decide +kernel

private theorem ok_root_1_5_11_b29_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_2.r.l.v).add T3_1.r.r.v).add T4_5.l.r.v).add T5_11.r.l.v) T1_9.r.l T2_2.r.l T3_1.r.r T4_5.l.r T5_11.r.l suffix8845 = some suffix8874 := by decide +kernel

private theorem ok_root_1_5_11_b29_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_2.r.l.v).add T3_1.r.r.v).add T4_5.l.r.v).add T5_11.r.r.v) T1_9.r.l T2_2.r.l T3_1.r.r T4_5.l.r T5_11.r.r suffix8874 = some suffix8875 := by decide +kernel

private theorem ok_root_1_5_11_b29_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_2.r.r.v).add T3_1.r.l.v).add T4_5.l.l.v).add T5_11.r.l.v) T1_9.r.l T2_2.r.r T3_1.r.l T4_5.l.l T5_11.r.l suffix8875 = some suffix8900 := by decide +kernel

private theorem ok_root_1_5_11_b29_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_2.r.r.v).add T3_1.r.l.v).add T4_5.l.l.v).add T5_11.r.r.v) T1_9.r.l T2_2.r.r T3_1.r.l T4_5.l.l T5_11.r.r suffix8900 = some suffix8911 := by decide +kernel

private theorem ok_root_1_5_11_b29_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_2.r.r.v).add T3_1.r.l.v).add T4_5.l.r.v).add T5_11.r.l.v) T1_9.r.l T2_2.r.r T3_1.r.l T4_5.l.r T5_11.r.l suffix8911 = some suffix8912 := by decide +kernel

private theorem ok_root_1_5_11_b29_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_2.r.r.v).add T3_1.r.l.v).add T4_5.l.r.v).add T5_11.r.r.v) T1_9.r.l T2_2.r.r T3_1.r.l T4_5.l.r T5_11.r.r suffix8912 = some suffix8913 := by decide +kernel

private theorem ok_root_1_5_11_b29_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_2.r.r.v).add T3_1.r.r.v).add T4_5.l.l.v).add T5_11.r.l.v) T1_9.r.l T2_2.r.r T3_1.r.r T4_5.l.l T5_11.r.l suffix8913 = some suffix8946 := by decide +kernel

private theorem ok_root_1_5_11_b29_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_2.r.r.v).add T3_1.r.r.v).add T4_5.l.l.v).add T5_11.r.r.v) T1_9.r.l T2_2.r.r T3_1.r.r T4_5.l.l T5_11.r.r suffix8946 = some suffix8947 := by decide +kernel

private theorem ok_root_1_5_11_b29_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_2.r.r.v).add T3_1.r.r.v).add T4_5.l.r.v).add T5_11.r.l.v) T1_9.r.l T2_2.r.r T3_1.r.r T4_5.l.r T5_11.r.l suffix8947 = some suffix8948 := by decide +kernel

private theorem ok_root_1_5_11_b29_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.l.v).add T2_2.r.r.v).add T3_1.r.r.v).add T4_5.l.r.v).add T5_11.r.r.v) T1_9.r.l T2_2.r.r T3_1.r.r T4_5.l.r T5_11.r.r suffix8948 = some suffix8949 := by decide +kernel

private theorem ok_root_1_5_11_b29_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_2.r.l.v).add T3_1.r.l.v).add T4_5.l.l.v).add T5_11.r.l.v) T1_9.r.r T2_2.r.l T3_1.r.l T4_5.l.l T5_11.r.l suffix8949 = some suffix8950 := by decide +kernel

private theorem ok_root_1_5_11_b29_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_2.r.l.v).add T3_1.r.l.v).add T4_5.l.l.v).add T5_11.r.r.v) T1_9.r.r T2_2.r.l T3_1.r.l T4_5.l.l T5_11.r.r suffix8950 = some suffix8951 := by decide +kernel

private theorem ok_root_1_5_11_b29_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_2.r.l.v).add T3_1.r.l.v).add T4_5.l.r.v).add T5_11.r.l.v) T1_9.r.r T2_2.r.l T3_1.r.l T4_5.l.r T5_11.r.l suffix8951 = some suffix8952 := by decide +kernel

private theorem ok_root_1_5_11_b29_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_2.r.l.v).add T3_1.r.l.v).add T4_5.l.r.v).add T5_11.r.r.v) T1_9.r.r T2_2.r.l T3_1.r.l T4_5.l.r T5_11.r.r suffix8952 = some suffix8953 := by decide +kernel

private theorem ok_root_1_5_11_b29_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_2.r.l.v).add T3_1.r.r.v).add T4_5.l.l.v).add T5_11.r.l.v) T1_9.r.r T2_2.r.l T3_1.r.r T4_5.l.l T5_11.r.l suffix8953 = some suffix8954 := by decide +kernel

private theorem ok_root_1_5_11_b29_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_2.r.l.v).add T3_1.r.r.v).add T4_5.l.l.v).add T5_11.r.r.v) T1_9.r.r T2_2.r.l T3_1.r.r T4_5.l.l T5_11.r.r suffix8954 = some suffix8955 := by decide +kernel

private theorem ok_root_1_5_11_b29_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_2.r.l.v).add T3_1.r.r.v).add T4_5.l.r.v).add T5_11.r.l.v) T1_9.r.r T2_2.r.l T3_1.r.r T4_5.l.r T5_11.r.l suffix8955 = some suffix8960 := by decide +kernel

private theorem ok_root_1_5_11_b29_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_2.r.l.v).add T3_1.r.r.v).add T4_5.l.r.v).add T5_11.r.r.v) T1_9.r.r T2_2.r.l T3_1.r.r T4_5.l.r T5_11.r.r suffix8960 = some suffix8961 := by decide +kernel

private theorem ok_root_1_5_11_b29_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_2.r.r.v).add T3_1.r.l.v).add T4_5.l.l.v).add T5_11.r.l.v) T1_9.r.r T2_2.r.r T3_1.r.l T4_5.l.l T5_11.r.l suffix8961 = some suffix8962 := by decide +kernel

private theorem ok_root_1_5_11_b29_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_2.r.r.v).add T3_1.r.l.v).add T4_5.l.l.v).add T5_11.r.r.v) T1_9.r.r T2_2.r.r T3_1.r.l T4_5.l.l T5_11.r.r suffix8962 = some suffix8963 := by decide +kernel

private theorem ok_root_1_5_11_b29_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_2.r.r.v).add T3_1.r.l.v).add T4_5.l.r.v).add T5_11.r.l.v) T1_9.r.r T2_2.r.r T3_1.r.l T4_5.l.r T5_11.r.l suffix8963 = some suffix8964 := by decide +kernel

private theorem ok_root_1_5_11_b29_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_2.r.r.v).add T3_1.r.l.v).add T4_5.l.r.v).add T5_11.r.r.v) T1_9.r.r T2_2.r.r T3_1.r.l T4_5.l.r T5_11.r.r suffix8964 = some suffix8965 := by decide +kernel

private theorem ok_root_1_5_11_b29_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_2.r.r.v).add T3_1.r.r.v).add T4_5.l.l.v).add T5_11.r.l.v) T1_9.r.r T2_2.r.r T3_1.r.r T4_5.l.l T5_11.r.l suffix8965 = some suffix8966 := by decide +kernel

private theorem ok_root_1_5_11_b29_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_2.r.r.v).add T3_1.r.r.v).add T4_5.l.l.v).add T5_11.r.r.v) T1_9.r.r T2_2.r.r T3_1.r.r T4_5.l.l T5_11.r.r suffix8966 = some suffix8967 := by decide +kernel

private theorem ok_root_1_5_11_b29_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_2.r.r.v).add T3_1.r.r.v).add T4_5.l.r.v).add T5_11.r.l.v) T1_9.r.r T2_2.r.r T3_1.r.r T4_5.l.r T5_11.r.l suffix8967 = some suffix8968 := by decide +kernel

private theorem ok_root_1_5_11_b29_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.r.r.v).add T2_2.r.r.v).add T3_1.r.r.v).add T4_5.l.r.v).add T5_11.r.r.v) T1_9.r.r T2_2.r.r T3_1.r.r T4_5.l.r T5_11.r.r suffix8968 = some suffix8969 := by decide +kernel

private theorem ok_root_1_5_11_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_2.r.v).add T3_1.r.v).add T4_5.l.v).add T5_11.r.v) T1_9.r T2_2.r T3_1.r T4_5.l T5_11.r suffix8692 = some suffix8969 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_9.r T2_2.r T3_1.r T4_5.l T5_11.r suffix8693 = some suffix8969
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8949)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8875)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8779)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8754)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8726)
            · exact ok_root_1_5_11_b29_b0
            · exact ok_root_1_5_11_b29_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8778)
            · exact ok_root_1_5_11_b29_b2
            · exact ok_root_1_5_11_b29_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8845)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8812)
            · exact ok_root_1_5_11_b29_b4
            · exact ok_root_1_5_11_b29_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8874)
            · exact ok_root_1_5_11_b29_b6
            · exact ok_root_1_5_11_b29_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8913)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8911)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8900)
            · exact ok_root_1_5_11_b29_b8
            · exact ok_root_1_5_11_b29_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8912)
            · exact ok_root_1_5_11_b29_b10
            · exact ok_root_1_5_11_b29_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8947)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8946)
            · exact ok_root_1_5_11_b29_b12
            · exact ok_root_1_5_11_b29_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8948)
            · exact ok_root_1_5_11_b29_b14
            · exact ok_root_1_5_11_b29_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8961)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8953)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8951)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8950)
            · exact ok_root_1_5_11_b29_b16
            · exact ok_root_1_5_11_b29_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8952)
            · exact ok_root_1_5_11_b29_b18
            · exact ok_root_1_5_11_b29_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8955)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8954)
            · exact ok_root_1_5_11_b29_b20
            · exact ok_root_1_5_11_b29_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8960)
            · exact ok_root_1_5_11_b29_b22
            · exact ok_root_1_5_11_b29_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8965)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8963)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8962)
            · exact ok_root_1_5_11_b29_b24
            · exact ok_root_1_5_11_b29_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8964)
            · exact ok_root_1_5_11_b29_b26
            · exact ok_root_1_5_11_b29_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8967)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8966)
            · exact ok_root_1_5_11_b29_b28
            · exact ok_root_1_5_11_b29_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8968)
            · exact ok_root_1_5_11_b29_b30
            · exact ok_root_1_5_11_b29_b31

private theorem ok_root_1_5_11_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_2.r.v).add T3_1.r.v).add T4_5.r.v).add T5_11.l.v) T1_9.r T2_2.r T3_1.r T4_5.r T5_11.l suffix8969 = some suffix8974 := by decide +kernel

private theorem ok_root_1_5_11_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_2.r.v).add T3_1.r.v).add T4_5.r.v).add T5_11.r.v) T1_9.r T2_2.r T3_1.r T4_5.r T5_11.r suffix8974 = some suffix8990 := by decide +kernel

private theorem ok_root_1_5_11 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_9.v).add T2_2.v).add T3_1.v).add T4_5.v).add T5_11.v) T1_9 T2_2 T3_1 T4_5 T5_11 suffix6826 = some suffix8990 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_9 T2_2 T3_1 T4_5 T5_11 suffix6827 = some suffix8990
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8301)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7547)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6996)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6995)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6940)
            · exact ok_root_1_5_11_b0
            · exact ok_root_1_5_11_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6996)
            · exact ok_root_1_5_11_b2
            · exact ok_root_1_5_11_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7545)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7242)
            · exact ok_root_1_5_11_b4
            · exact ok_root_1_5_11_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7546)
            · exact ok_root_1_5_11_b6
            · exact ok_root_1_5_11_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7666)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7664)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7632)
            · exact ok_root_1_5_11_b8
            · exact ok_root_1_5_11_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7665)
            · exact ok_root_1_5_11_b10
            · exact ok_root_1_5_11_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8293)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7963)
            · exact ok_root_1_5_11_b12
            · exact ok_root_1_5_11_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8294)
            · exact ok_root_1_5_11_b14
            · exact ok_root_1_5_11_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8529)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8314)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8313)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8306)
            · exact ok_root_1_5_11_b16
            · exact ok_root_1_5_11_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8313)
            · exact ok_root_1_5_11_b18
            · exact ok_root_1_5_11_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8527)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8360)
            · exact ok_root_1_5_11_b20
            · exact ok_root_1_5_11_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8528)
            · exact ok_root_1_5_11_b22
            · exact ok_root_1_5_11_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8547)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8545)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8536)
            · exact ok_root_1_5_11_b24
            · exact ok_root_1_5_11_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8546)
            · exact ok_root_1_5_11_b26
            · exact ok_root_1_5_11_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8969)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8692)
            · exact ok_root_1_5_11_b28
            · exact ok_root_1_5_11_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8974)
            · exact ok_root_1_5_11_b30
            · exact ok_root_1_5_11_b31

private theorem ok_root_1_5 : run_root_1 T4_5 suffix6743 = some suffix8990 := by
  have h12 : allH [] run_root_1_5 suffix8990 = some suffix8990 := rfl
  have h11 := prepend (f := run_root_1_5) ok_root_1_5_11 h12
  have h10 := prepend (f := run_root_1_5) ok_root_1_5_10 h11
  have h9 := prepend (f := run_root_1_5) ok_root_1_5_9 h10
  have h8 := prepend (f := run_root_1_5) ok_root_1_5_8 h9
  have h7 := prepend (f := run_root_1_5) ok_root_1_5_7 h8
  have h6 := prepend (f := run_root_1_5) ok_root_1_5_6 h7
  have h5 := prepend (f := run_root_1_5) ok_root_1_5_5 h6
  have h4 := prepend (f := run_root_1_5) ok_root_1_5_4 h5
  have h3 := prepend (f := run_root_1_5) ok_root_1_5_3 h4
  have h2 := prepend (f := run_root_1_5) ok_root_1_5_2 h3
  have h1 := prepend (f := run_root_1_5) ok_root_1_5_1 h2
  have h0 := prepend (f := run_root_1_5) ok_root_1_5_0 h1
  exact h0

private theorem ok_root_1_6 : run_root_1 T4_6 suffix8990 = some suffix8994 := by decide +kernel

private theorem ok_root_1_7 : run_root_1 T4_7 suffix8994 = some suffix8996 := by decide +kernel

private theorem ok_root_1_8 : run_root_1 T4_8 suffix8996 = some suffix8998 := by decide +kernel

private theorem ok_root_1_9 : run_root_1 T4_9 suffix8998 = some suffix8999 := by decide +kernel

private theorem ok_root_1_10 : run_root_1 T4_10 suffix8999 = some suffix8999 := by decide +kernel

private theorem ok_root_1_11 : run_root_1 T4_11 suffix8999 = some suffix8999 := by decide +kernel

private theorem ok_root_1 : run_root T3_1 suffix31 = some suffix8999 := by
  have h12 : allH [] run_root_1 suffix8999 = some suffix8999 := rfl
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

private noncomputable def run_root_2 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_9.v).add T2_2.v).add T3_2.v).add v.v) T1_9 T2_2 T3_2 v L5

private theorem ok_root_2_0 : run_root_2 T4_0 suffix8999 = some suffix9001 := by decide +kernel

private theorem ok_root_2_1 : run_root_2 T4_1 suffix9001 = some suffix9003 := by decide +kernel

private theorem ok_root_2_2 : run_root_2 T4_2 suffix9003 = some suffix9003 := by decide +kernel

private theorem ok_root_2_3 : run_root_2 T4_3 suffix9003 = some suffix9005 := by decide +kernel

private theorem ok_root_2_4 : run_root_2 T4_4 suffix9005 = some suffix9150 := by decide +kernel

private theorem ok_root_2_5 : run_root_2 T4_5 suffix9150 = some suffix9282 := by decide +kernel

private theorem ok_root_2_6 : run_root_2 T4_6 suffix9282 = some suffix9286 := by decide +kernel

private theorem ok_root_2_7 : run_root_2 T4_7 suffix9286 = some suffix9286 := by decide +kernel

private theorem ok_root_2_8 : run_root_2 T4_8 suffix9286 = some suffix9286 := by decide +kernel

private theorem ok_root_2_9 : run_root_2 T4_9 suffix9286 = some suffix9288 := by decide +kernel

private theorem ok_root_2_10 : run_root_2 T4_10 suffix9288 = some suffix9371 := by decide +kernel

private theorem ok_root_2_11 : run_root_2 T4_11 suffix9371 = some suffix9374 := by decide +kernel

private theorem ok_root_2 : run_root T3_2 suffix8999 = some suffix9374 := by
  have h12 : allH [] run_root_2 suffix9374 = some suffix9374 := rfl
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
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_9.v).add T2_2.v).add T3_3.v).add v.v) T1_9 T2_2 T3_3 v L5

private theorem ok_root_3_0 : run_root_3 T4_0 suffix9374 = some suffix9394 := by decide +kernel

private theorem ok_root_3_1 : run_root_3 T4_1 suffix9394 = some suffix9421 := by decide +kernel

private theorem ok_root_3_2 : run_root_3 T4_2 suffix9421 = some suffix9424 := by decide +kernel

private theorem ok_root_3_3 : run_root_3 T4_3 suffix9424 = some suffix9424 := by decide +kernel

private theorem ok_root_3_4 : run_root_3 T4_4 suffix9424 = some suffix9426 := by decide +kernel

private theorem ok_root_3_5 : run_root_3 T4_5 suffix9426 = some suffix9428 := by decide +kernel

private theorem ok_root_3_6 : run_root_3 T4_6 suffix9428 = some suffix9428 := by decide +kernel

private theorem ok_root_3_7 : run_root_3 T4_7 suffix9428 = some suffix9428 := by decide +kernel

private theorem ok_root_3_8 : run_root_3 T4_8 suffix9428 = some suffix9428 := by decide +kernel

private theorem ok_root_3_9 : run_root_3 T4_9 suffix9428 = some suffix9433 := by decide +kernel

private noncomputable def run_root_3_10 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_9.v).add T2_2.v).add T3_3.v).add T4_10.v).add v.v) T1_9 T2_2 T3_3 T4_10 v

private theorem ok_root_3_10_0 : run_root_3_10 T5_0 suffix9433 = some suffix9434 := by decide +kernel

private theorem ok_root_3_10_1 : run_root_3_10 T5_1 suffix9434 = some suffix9434 := by decide +kernel

private theorem ok_root_3_10_2 : run_root_3_10 T5_2 suffix9434 = some suffix9434 := by decide +kernel

private theorem ok_root_3_10_3 : run_root_3_10 T5_3 suffix9434 = some suffix9434 := by decide +kernel

private theorem ok_root_3_10_4 : run_root_3_10 T5_4 suffix9434 = some suffix9434 := by decide +kernel

private theorem ok_root_3_10_5 : run_root_3_10 T5_5 suffix9434 = some suffix9434 := by decide +kernel

private theorem ok_root_3_10_6 : run_root_3_10 T5_6 suffix9434 = some suffix9434 := by decide +kernel

private theorem ok_root_3_10_7 : run_root_3_10 T5_7 suffix9434 = some suffix9434 := by decide +kernel

private theorem ok_root_3_10_8 : run_root_3_10 T5_8 suffix9434 = some suffix9438 := by decide +kernel

private theorem ok_root_3_10_9_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_2.l.v).add T3_3.l.v).add T4_10.l.v).add T5_9.l.v) T1_9.l T2_2.l T3_3.l T4_10.l T5_9.l suffix9439 = some suffix9520 := by decide +kernel

private theorem ok_root_3_10_9_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_2.l.v).add T3_3.l.v).add T4_10.l.v).add T5_9.r.v) T1_9.l T2_2.l T3_3.l T4_10.l T5_9.r suffix9520 = some suffix9685 := by decide +kernel

private theorem ok_root_3_10_9_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_2.l.v).add T3_3.l.v).add T4_10.r.v).add T5_9.l.v) T1_9.l T2_2.l T3_3.l T4_10.r T5_9.l suffix9685 = some suffix9828 := by decide +kernel

private theorem ok_root_3_10_9_b3_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.l.l.v).add T3_3.l.l.v).add T4_10.r.l.v).add T5_9.r.l.v) T1_9.l.l T2_2.l.l T3_3.l.l T4_10.r.l T5_9.r.l suffix9829 = some suffix9862 := by decide +kernel

private theorem ok_root_3_10_9_b3_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.l.l.v).add T3_3.l.l.v).add T4_10.r.l.v).add T5_9.r.r.v) T1_9.l.l T2_2.l.l T3_3.l.l T4_10.r.l T5_9.r.r suffix9862 = some suffix9887 := by decide +kernel

private theorem ok_root_3_10_9_b3_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.l.l.v).add T3_3.l.l.v).add T4_10.r.r.v).add T5_9.r.l.v) T1_9.l.l T2_2.l.l T3_3.l.l T4_10.r.r T5_9.r.l suffix9887 = some suffix9911 := by decide +kernel

private theorem ok_root_3_10_9_b3_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.l.l.v).add T3_3.l.l.v).add T4_10.r.r.v).add T5_9.r.r.v) T1_9.l.l T2_2.l.l T3_3.l.l T4_10.r.r T5_9.r.r suffix9911 = some suffix9918 := by decide +kernel

private theorem ok_root_3_10_9_b3_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.l.l.v).add T3_3.l.r.v).add T4_10.r.l.v).add T5_9.r.l.v) T1_9.l.l T2_2.l.l T3_3.l.r T4_10.r.l T5_9.r.l suffix9918 = some suffix9951 := by decide +kernel

private theorem ok_root_3_10_9_b3_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.l.l.v).add T3_3.l.r.v).add T4_10.r.l.v).add T5_9.r.r.v) T1_9.l.l T2_2.l.l T3_3.l.r T4_10.r.l T5_9.r.r suffix9951 = some suffix9984 := by decide +kernel

private theorem ok_root_3_10_9_b3_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.l.l.v).add T3_3.l.r.v).add T4_10.r.r.v).add T5_9.r.l.v) T1_9.l.l T2_2.l.l T3_3.l.r T4_10.r.r T5_9.r.l suffix9984 = some suffix10017 := by decide +kernel

private theorem ok_root_3_10_9_b3_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.l.l.v).add T3_3.l.r.v).add T4_10.r.r.v).add T5_9.r.r.v) T1_9.l.l T2_2.l.l T3_3.l.r T4_10.r.r T5_9.r.r suffix10017 = some suffix10046 := by decide +kernel

private theorem ok_root_3_10_9_b3_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.l.r.v).add T3_3.l.l.v).add T4_10.r.l.v).add T5_9.r.l.v) T1_9.l.l T2_2.l.r T3_3.l.l T4_10.r.l T5_9.r.l suffix10046 = some suffix10047 := by decide +kernel

private theorem ok_root_3_10_9_b3_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.l.r.v).add T3_3.l.l.v).add T4_10.r.l.v).add T5_9.r.r.v) T1_9.l.l T2_2.l.r T3_3.l.l T4_10.r.l T5_9.r.r suffix10047 = some suffix10054 := by decide +kernel

private theorem ok_root_3_10_9_b3_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.l.r.v).add T3_3.l.l.v).add T4_10.r.r.v).add T5_9.r.l.v) T1_9.l.l T2_2.l.r T3_3.l.l T4_10.r.r T5_9.r.l suffix10054 = some suffix10055 := by decide +kernel

private theorem ok_root_3_10_9_b3_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.l.r.v).add T3_3.l.l.v).add T4_10.r.r.v).add T5_9.r.r.v) T1_9.l.l T2_2.l.r T3_3.l.l T4_10.r.r T5_9.r.r suffix10055 = some suffix10056 := by decide +kernel

private theorem ok_root_3_10_9_b3_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.l.r.v).add T3_3.l.r.v).add T4_10.r.l.v).add T5_9.r.l.v) T1_9.l.l T2_2.l.r T3_3.l.r T4_10.r.l T5_9.r.l suffix10056 = some suffix10086 := by decide +kernel

private theorem ok_root_3_10_9_b3_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.l.r.v).add T3_3.l.r.v).add T4_10.r.l.v).add T5_9.r.r.v) T1_9.l.l T2_2.l.r T3_3.l.r T4_10.r.l T5_9.r.r suffix10086 = some suffix10115 := by decide +kernel

private theorem ok_root_3_10_9_b3_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.l.r.v).add T3_3.l.r.v).add T4_10.r.r.v).add T5_9.r.l.v) T1_9.l.l T2_2.l.r T3_3.l.r T4_10.r.r T5_9.r.l suffix10115 = some suffix10129 := by decide +kernel

private theorem ok_root_3_10_9_b3_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.l.r.v).add T3_3.l.r.v).add T4_10.r.r.v).add T5_9.r.r.v) T1_9.l.l T2_2.l.r T3_3.l.r T4_10.r.r T5_9.r.r suffix10129 = some suffix10142 := by decide +kernel

private theorem ok_root_3_10_9_b3_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_2.l.l.v).add T3_3.l.l.v).add T4_10.r.l.v).add T5_9.r.l.v) T1_9.l.r T2_2.l.l T3_3.l.l T4_10.r.l T5_9.r.l suffix10142 = some suffix10143 := by decide +kernel

private theorem ok_root_3_10_9_b3_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_2.l.l.v).add T3_3.l.l.v).add T4_10.r.l.v).add T5_9.r.r.v) T1_9.l.r T2_2.l.l T3_3.l.l T4_10.r.l T5_9.r.r suffix10143 = some suffix10144 := by decide +kernel

private theorem ok_root_3_10_9_b3_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_2.l.l.v).add T3_3.l.l.v).add T4_10.r.r.v).add T5_9.r.l.v) T1_9.l.r T2_2.l.l T3_3.l.l T4_10.r.r T5_9.r.l suffix10144 = some suffix10152 := by decide +kernel

private theorem ok_root_3_10_9_b3_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_2.l.l.v).add T3_3.l.l.v).add T4_10.r.r.v).add T5_9.r.r.v) T1_9.l.r T2_2.l.l T3_3.l.l T4_10.r.r T5_9.r.r suffix10152 = some suffix10153 := by decide +kernel

private theorem ok_root_3_10_9_b3_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_2.l.l.v).add T3_3.l.r.v).add T4_10.r.l.v).add T5_9.r.l.v) T1_9.l.r T2_2.l.l T3_3.l.r T4_10.r.l T5_9.r.l suffix10153 = some suffix10186 := by decide +kernel

private theorem ok_root_3_10_9_b3_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_2.l.l.v).add T3_3.l.r.v).add T4_10.r.l.v).add T5_9.r.r.v) T1_9.l.r T2_2.l.l T3_3.l.r T4_10.r.l T5_9.r.r suffix10186 = some suffix10208 := by decide +kernel

private theorem ok_root_3_10_9_b3_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_2.l.l.v).add T3_3.l.r.v).add T4_10.r.r.v).add T5_9.r.l.v) T1_9.l.r T2_2.l.l T3_3.l.r T4_10.r.r T5_9.r.l suffix10208 = some suffix10239 := by decide +kernel

private theorem ok_root_3_10_9_b3_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_2.l.l.v).add T3_3.l.r.v).add T4_10.r.r.v).add T5_9.r.r.v) T1_9.l.r T2_2.l.l T3_3.l.r T4_10.r.r T5_9.r.r suffix10239 = some suffix10259 := by decide +kernel

private theorem ok_root_3_10_9_b3_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_2.l.r.v).add T3_3.l.l.v).add T4_10.r.l.v).add T5_9.r.l.v) T1_9.l.r T2_2.l.r T3_3.l.l T4_10.r.l T5_9.r.l suffix10259 = some suffix10260 := by decide +kernel

private theorem ok_root_3_10_9_b3_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_2.l.r.v).add T3_3.l.l.v).add T4_10.r.l.v).add T5_9.r.r.v) T1_9.l.r T2_2.l.r T3_3.l.l T4_10.r.l T5_9.r.r suffix10260 = some suffix10261 := by decide +kernel

private theorem ok_root_3_10_9_b3_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_2.l.r.v).add T3_3.l.l.v).add T4_10.r.r.v).add T5_9.r.l.v) T1_9.l.r T2_2.l.r T3_3.l.l T4_10.r.r T5_9.r.l suffix10261 = some suffix10262 := by decide +kernel

private theorem ok_root_3_10_9_b3_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_2.l.r.v).add T3_3.l.l.v).add T4_10.r.r.v).add T5_9.r.r.v) T1_9.l.r T2_2.l.r T3_3.l.l T4_10.r.r T5_9.r.r suffix10262 = some suffix10263 := by decide +kernel

private theorem ok_root_3_10_9_b3_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_2.l.r.v).add T3_3.l.r.v).add T4_10.r.l.v).add T5_9.r.l.v) T1_9.l.r T2_2.l.r T3_3.l.r T4_10.r.l T5_9.r.l suffix10263 = some suffix10264 := by decide +kernel

private theorem ok_root_3_10_9_b3_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_2.l.r.v).add T3_3.l.r.v).add T4_10.r.l.v).add T5_9.r.r.v) T1_9.l.r T2_2.l.r T3_3.l.r T4_10.r.l T5_9.r.r suffix10264 = some suffix10265 := by decide +kernel

private theorem ok_root_3_10_9_b3_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_2.l.r.v).add T3_3.l.r.v).add T4_10.r.r.v).add T5_9.r.l.v) T1_9.l.r T2_2.l.r T3_3.l.r T4_10.r.r T5_9.r.l suffix10265 = some suffix10266 := by decide +kernel

private theorem ok_root_3_10_9_b3_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_2.l.r.v).add T3_3.l.r.v).add T4_10.r.r.v).add T5_9.r.r.v) T1_9.l.r T2_2.l.r T3_3.l.r T4_10.r.r T5_9.r.r suffix10266 = some suffix10272 := by decide +kernel

private theorem ok_root_3_10_9_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_2.l.v).add T3_3.l.v).add T4_10.r.v).add T5_9.r.v) T1_9.l T2_2.l T3_3.l T4_10.r T5_9.r suffix9828 = some suffix10272 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_9.l T2_2.l T3_3.l T4_10.r T5_9.r suffix9829 = some suffix10272
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10142)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10046)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9918)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9887)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9862)
            · exact ok_root_3_10_9_b3_b0
            · exact ok_root_3_10_9_b3_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9911)
            · exact ok_root_3_10_9_b3_b2
            · exact ok_root_3_10_9_b3_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9984)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9951)
            · exact ok_root_3_10_9_b3_b4
            · exact ok_root_3_10_9_b3_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10017)
            · exact ok_root_3_10_9_b3_b6
            · exact ok_root_3_10_9_b3_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10056)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10054)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10047)
            · exact ok_root_3_10_9_b3_b8
            · exact ok_root_3_10_9_b3_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10055)
            · exact ok_root_3_10_9_b3_b10
            · exact ok_root_3_10_9_b3_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10115)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10086)
            · exact ok_root_3_10_9_b3_b12
            · exact ok_root_3_10_9_b3_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10129)
            · exact ok_root_3_10_9_b3_b14
            · exact ok_root_3_10_9_b3_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10259)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10153)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10144)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10143)
            · exact ok_root_3_10_9_b3_b16
            · exact ok_root_3_10_9_b3_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10152)
            · exact ok_root_3_10_9_b3_b18
            · exact ok_root_3_10_9_b3_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10208)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10186)
            · exact ok_root_3_10_9_b3_b20
            · exact ok_root_3_10_9_b3_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10239)
            · exact ok_root_3_10_9_b3_b22
            · exact ok_root_3_10_9_b3_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10263)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10261)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10260)
            · exact ok_root_3_10_9_b3_b24
            · exact ok_root_3_10_9_b3_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10262)
            · exact ok_root_3_10_9_b3_b26
            · exact ok_root_3_10_9_b3_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10265)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10264)
            · exact ok_root_3_10_9_b3_b28
            · exact ok_root_3_10_9_b3_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10266)
            · exact ok_root_3_10_9_b3_b30
            · exact ok_root_3_10_9_b3_b31

private theorem ok_root_3_10_9_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_2.l.v).add T3_3.r.v).add T4_10.l.v).add T5_9.l.v) T1_9.l T2_2.l T3_3.r T4_10.l T5_9.l suffix10272 = some suffix10308 := by decide +kernel

private theorem ok_root_3_10_9_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_2.l.v).add T3_3.r.v).add T4_10.l.v).add T5_9.r.v) T1_9.l T2_2.l T3_3.r T4_10.l T5_9.r suffix10308 = some suffix10454 := by decide +kernel

private theorem ok_root_3_10_9_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_2.l.v).add T3_3.r.v).add T4_10.r.v).add T5_9.l.v) T1_9.l T2_2.l T3_3.r T4_10.r T5_9.l suffix10454 = some suffix10568 := by decide +kernel

private theorem ok_root_3_10_9_b7_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.l.l.v).add T3_3.r.l.v).add T4_10.r.l.v).add T5_9.r.l.v) T1_9.l.l T2_2.l.l T3_3.r.l T4_10.r.l T5_9.r.l suffix10569 = some suffix10602 := by decide +kernel

private theorem ok_root_3_10_9_b7_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.l.l.v).add T3_3.r.l.v).add T4_10.r.l.v).add T5_9.r.r.v) T1_9.l.l T2_2.l.l T3_3.r.l T4_10.r.l T5_9.r.r suffix10602 = some suffix10635 := by decide +kernel

private theorem ok_root_3_10_9_b7_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.l.l.v).add T3_3.r.l.v).add T4_10.r.r.v).add T5_9.r.l.v) T1_9.l.l T2_2.l.l T3_3.r.l T4_10.r.r T5_9.r.l suffix10635 = some suffix10668 := by decide +kernel

private theorem ok_root_3_10_9_b7_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.l.l.v).add T3_3.r.l.v).add T4_10.r.r.v).add T5_9.r.r.v) T1_9.l.l T2_2.l.l T3_3.r.l T4_10.r.r T5_9.r.r suffix10668 = some suffix10700 := by decide +kernel

private theorem ok_root_3_10_9_b7_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.l.l.v).add T3_3.r.r.v).add T4_10.r.l.v).add T5_9.r.l.v) T1_9.l.l T2_2.l.l T3_3.r.r T4_10.r.l T5_9.r.l suffix10700 = some suffix10733 := by decide +kernel

private theorem ok_root_3_10_9_b7_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.l.l.v).add T3_3.r.r.v).add T4_10.r.l.v).add T5_9.r.r.v) T1_9.l.l T2_2.l.l T3_3.r.r T4_10.r.l T5_9.r.r suffix10733 = some suffix10734 := by decide +kernel

private theorem ok_root_3_10_9_b7_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.l.l.v).add T3_3.r.r.v).add T4_10.r.r.v).add T5_9.r.l.v) T1_9.l.l T2_2.l.l T3_3.r.r T4_10.r.r T5_9.r.l suffix10734 = some suffix10754 := by decide +kernel

private theorem ok_root_3_10_9_b7_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.l.l.v).add T3_3.r.r.v).add T4_10.r.r.v).add T5_9.r.r.v) T1_9.l.l T2_2.l.l T3_3.r.r T4_10.r.r T5_9.r.r suffix10754 = some suffix10767 := by decide +kernel

private theorem ok_root_3_10_9_b7_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.l.r.v).add T3_3.r.l.v).add T4_10.r.l.v).add T5_9.r.l.v) T1_9.l.l T2_2.l.r T3_3.r.l T4_10.r.l T5_9.r.l suffix10767 = some suffix10800 := by decide +kernel

private theorem ok_root_3_10_9_b7_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.l.r.v).add T3_3.r.l.v).add T4_10.r.l.v).add T5_9.r.r.v) T1_9.l.l T2_2.l.r T3_3.r.l T4_10.r.l T5_9.r.r suffix10800 = some suffix10833 := by decide +kernel

private theorem ok_root_3_10_9_b7_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.l.r.v).add T3_3.r.l.v).add T4_10.r.r.v).add T5_9.r.l.v) T1_9.l.l T2_2.l.r T3_3.r.l T4_10.r.r T5_9.r.l suffix10833 = some suffix10853 := by decide +kernel

private theorem ok_root_3_10_9_b7_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.l.r.v).add T3_3.r.l.v).add T4_10.r.r.v).add T5_9.r.r.v) T1_9.l.l T2_2.l.r T3_3.r.l T4_10.r.r T5_9.r.r suffix10853 = some suffix10875 := by decide +kernel

private theorem ok_root_3_10_9_b7_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.l.r.v).add T3_3.r.r.v).add T4_10.r.l.v).add T5_9.r.l.v) T1_9.l.l T2_2.l.r T3_3.r.r T4_10.r.l T5_9.r.l suffix10875 = some suffix10876 := by decide +kernel

private theorem ok_root_3_10_9_b7_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.l.r.v).add T3_3.r.r.v).add T4_10.r.l.v).add T5_9.r.r.v) T1_9.l.l T2_2.l.r T3_3.r.r T4_10.r.l T5_9.r.r suffix10876 = some suffix10877 := by decide +kernel

private theorem ok_root_3_10_9_b7_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.l.r.v).add T3_3.r.r.v).add T4_10.r.r.v).add T5_9.r.l.v) T1_9.l.l T2_2.l.r T3_3.r.r T4_10.r.r T5_9.r.l suffix10877 = some suffix10878 := by decide +kernel

private theorem ok_root_3_10_9_b7_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_2.l.r.v).add T3_3.r.r.v).add T4_10.r.r.v).add T5_9.r.r.v) T1_9.l.l T2_2.l.r T3_3.r.r T4_10.r.r T5_9.r.r suffix10878 = some suffix10889 := by decide +kernel

private theorem ok_root_3_10_9_b7_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_2.l.l.v).add T3_3.r.l.v).add T4_10.r.l.v).add T5_9.r.l.v) T1_9.l.r T2_2.l.l T3_3.r.l T4_10.r.l T5_9.r.l suffix10889 = some suffix10921 := by decide +kernel

private theorem ok_root_3_10_9_b7_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_2.l.l.v).add T3_3.r.l.v).add T4_10.r.l.v).add T5_9.r.r.v) T1_9.l.r T2_2.l.l T3_3.r.l T4_10.r.l T5_9.r.r suffix10921 = some suffix10951 := by decide +kernel

private theorem ok_root_3_10_9_b7_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_2.l.l.v).add T3_3.r.l.v).add T4_10.r.r.v).add T5_9.r.l.v) T1_9.l.r T2_2.l.l T3_3.r.l T4_10.r.r T5_9.r.l suffix10951 = some suffix10984 := by decide +kernel

private theorem ok_root_3_10_9_b7_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_2.l.l.v).add T3_3.r.l.v).add T4_10.r.r.v).add T5_9.r.r.v) T1_9.l.r T2_2.l.l T3_3.r.l T4_10.r.r T5_9.r.r suffix10984 = some suffix11017 := by decide +kernel

private theorem ok_root_3_10_9_b7_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_2.l.l.v).add T3_3.r.r.v).add T4_10.r.l.v).add T5_9.r.l.v) T1_9.l.r T2_2.l.l T3_3.r.r T4_10.r.l T5_9.r.l suffix11017 = some suffix11039 := by decide +kernel

private theorem ok_root_3_10_9_b7_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_2.l.l.v).add T3_3.r.r.v).add T4_10.r.l.v).add T5_9.r.r.v) T1_9.l.r T2_2.l.l T3_3.r.r T4_10.r.l T5_9.r.r suffix11039 = some suffix11063 := by decide +kernel

private theorem ok_root_3_10_9_b7_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_2.l.l.v).add T3_3.r.r.v).add T4_10.r.r.v).add T5_9.r.l.v) T1_9.l.r T2_2.l.l T3_3.r.r T4_10.r.r T5_9.r.l suffix11063 = some suffix11092 := by decide +kernel

private theorem ok_root_3_10_9_b7_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_2.l.l.v).add T3_3.r.r.v).add T4_10.r.r.v).add T5_9.r.r.v) T1_9.l.r T2_2.l.l T3_3.r.r T4_10.r.r T5_9.r.r suffix11092 = some suffix11093 := by decide +kernel

private theorem ok_root_3_10_9_b7_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_2.l.r.v).add T3_3.r.l.v).add T4_10.r.l.v).add T5_9.r.l.v) T1_9.l.r T2_2.l.r T3_3.r.l T4_10.r.l T5_9.r.l suffix11093 = some suffix11114 := by decide +kernel

private theorem ok_root_3_10_9_b7_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_2.l.r.v).add T3_3.r.l.v).add T4_10.r.l.v).add T5_9.r.r.v) T1_9.l.r T2_2.l.r T3_3.r.l T4_10.r.l T5_9.r.r suffix11114 = some suffix11138 := by decide +kernel

private theorem ok_root_3_10_9_b7_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_2.l.r.v).add T3_3.r.l.v).add T4_10.r.r.v).add T5_9.r.l.v) T1_9.l.r T2_2.l.r T3_3.r.l T4_10.r.r T5_9.r.l suffix11138 = some suffix11157 := by decide +kernel

private theorem ok_root_3_10_9_b7_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_2.l.r.v).add T3_3.r.l.v).add T4_10.r.r.v).add T5_9.r.r.v) T1_9.l.r T2_2.l.r T3_3.r.l T4_10.r.r T5_9.r.r suffix11157 = some suffix11181 := by decide +kernel

private theorem ok_root_3_10_9_b7_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_2.l.r.v).add T3_3.r.r.v).add T4_10.r.l.v).add T5_9.r.l.v) T1_9.l.r T2_2.l.r T3_3.r.r T4_10.r.l T5_9.r.l suffix11181 = some suffix11189 := by decide +kernel

private theorem ok_root_3_10_9_b7_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_2.l.r.v).add T3_3.r.r.v).add T4_10.r.l.v).add T5_9.r.r.v) T1_9.l.r T2_2.l.r T3_3.r.r T4_10.r.l T5_9.r.r suffix11189 = some suffix11209 := by decide +kernel

private theorem ok_root_3_10_9_b7_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_2.l.r.v).add T3_3.r.r.v).add T4_10.r.r.v).add T5_9.r.l.v) T1_9.l.r T2_2.l.r T3_3.r.r T4_10.r.r T5_9.r.l suffix11209 = some suffix11210 := by decide +kernel

private theorem ok_root_3_10_9_b7_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_2.l.r.v).add T3_3.r.r.v).add T4_10.r.r.v).add T5_9.r.r.v) T1_9.l.r T2_2.l.r T3_3.r.r T4_10.r.r T5_9.r.r suffix11210 = some suffix11211 := by decide +kernel

private theorem ok_root_3_10_9_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_2.l.v).add T3_3.r.v).add T4_10.r.v).add T5_9.r.v) T1_9.l T2_2.l T3_3.r T4_10.r T5_9.r suffix10568 = some suffix11211 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_9.l T2_2.l T3_3.r T4_10.r T5_9.r suffix10569 = some suffix11211
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10889)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10767)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10700)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10635)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10602)
            · exact ok_root_3_10_9_b7_b0
            · exact ok_root_3_10_9_b7_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10668)
            · exact ok_root_3_10_9_b7_b2
            · exact ok_root_3_10_9_b7_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10734)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10733)
            · exact ok_root_3_10_9_b7_b4
            · exact ok_root_3_10_9_b7_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10754)
            · exact ok_root_3_10_9_b7_b6
            · exact ok_root_3_10_9_b7_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10875)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10833)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10800)
            · exact ok_root_3_10_9_b7_b8
            · exact ok_root_3_10_9_b7_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10853)
            · exact ok_root_3_10_9_b7_b10
            · exact ok_root_3_10_9_b7_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10877)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10876)
            · exact ok_root_3_10_9_b7_b12
            · exact ok_root_3_10_9_b7_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10878)
            · exact ok_root_3_10_9_b7_b14
            · exact ok_root_3_10_9_b7_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11093)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11017)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10951)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10921)
            · exact ok_root_3_10_9_b7_b16
            · exact ok_root_3_10_9_b7_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10984)
            · exact ok_root_3_10_9_b7_b18
            · exact ok_root_3_10_9_b7_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11063)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11039)
            · exact ok_root_3_10_9_b7_b20
            · exact ok_root_3_10_9_b7_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11092)
            · exact ok_root_3_10_9_b7_b22
            · exact ok_root_3_10_9_b7_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11181)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11138)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11114)
            · exact ok_root_3_10_9_b7_b24
            · exact ok_root_3_10_9_b7_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11157)
            · exact ok_root_3_10_9_b7_b26
            · exact ok_root_3_10_9_b7_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11209)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11189)
            · exact ok_root_3_10_9_b7_b28
            · exact ok_root_3_10_9_b7_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11210)
            · exact ok_root_3_10_9_b7_b30
            · exact ok_root_3_10_9_b7_b31

private theorem ok_root_3_10_9_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_2.r.v).add T3_3.l.v).add T4_10.l.v).add T5_9.l.v) T1_9.l T2_2.r T3_3.l T4_10.l T5_9.l suffix11211 = some suffix11212 := by decide +kernel

private theorem ok_root_3_10_9_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_2.r.v).add T3_3.l.v).add T4_10.l.v).add T5_9.r.v) T1_9.l T2_2.r T3_3.l T4_10.l T5_9.r suffix11212 = some suffix11213 := by decide +kernel

private theorem ok_root_3_10_9_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_2.r.v).add T3_3.l.v).add T4_10.r.v).add T5_9.l.v) T1_9.l T2_2.r T3_3.l T4_10.r T5_9.l suffix11213 = some suffix11214 := by decide +kernel

private theorem ok_root_3_10_9_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_2.r.v).add T3_3.l.v).add T4_10.r.v).add T5_9.r.v) T1_9.l T2_2.r T3_3.l T4_10.r T5_9.r suffix11214 = some suffix11215 := by decide +kernel

private theorem ok_root_3_10_9_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_2.r.v).add T3_3.r.v).add T4_10.l.v).add T5_9.l.v) T1_9.l T2_2.r T3_3.r T4_10.l T5_9.l suffix11215 = some suffix11216 := by decide +kernel

private theorem ok_root_3_10_9_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_2.r.v).add T3_3.r.v).add T4_10.l.v).add T5_9.r.v) T1_9.l T2_2.r T3_3.r T4_10.l T5_9.r suffix11216 = some suffix11217 := by decide +kernel

private theorem ok_root_3_10_9_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_2.r.v).add T3_3.r.v).add T4_10.r.v).add T5_9.l.v) T1_9.l T2_2.r T3_3.r T4_10.r T5_9.l suffix11217 = some suffix11218 := by decide +kernel

private theorem ok_root_3_10_9_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_2.r.v).add T3_3.r.v).add T4_10.r.v).add T5_9.r.v) T1_9.l T2_2.r T3_3.r T4_10.r T5_9.r suffix11218 = some suffix11235 := by decide +kernel

private theorem ok_root_3_10_9_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_2.l.v).add T3_3.l.v).add T4_10.l.v).add T5_9.l.v) T1_9.r T2_2.l T3_3.l T4_10.l T5_9.l suffix11235 = some suffix11236 := by decide +kernel

private theorem ok_root_3_10_9_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_2.l.v).add T3_3.l.v).add T4_10.l.v).add T5_9.r.v) T1_9.r T2_2.l T3_3.l T4_10.l T5_9.r suffix11236 = some suffix11237 := by decide +kernel

private theorem ok_root_3_10_9_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_2.l.v).add T3_3.l.v).add T4_10.r.v).add T5_9.l.v) T1_9.r T2_2.l T3_3.l T4_10.r T5_9.l suffix11237 = some suffix11240 := by decide +kernel

private theorem ok_root_3_10_9_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_2.l.v).add T3_3.l.v).add T4_10.r.v).add T5_9.r.v) T1_9.r T2_2.l T3_3.l T4_10.r T5_9.r suffix11240 = some suffix11247 := by decide +kernel

private theorem ok_root_3_10_9_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_2.l.v).add T3_3.r.v).add T4_10.l.v).add T5_9.l.v) T1_9.r T2_2.l T3_3.r T4_10.l T5_9.l suffix11247 = some suffix11248 := by decide +kernel

private theorem ok_root_3_10_9_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_2.l.v).add T3_3.r.v).add T4_10.l.v).add T5_9.r.v) T1_9.r T2_2.l T3_3.r T4_10.l T5_9.r suffix11248 = some suffix11249 := by decide +kernel

private theorem ok_root_3_10_9_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_2.l.v).add T3_3.r.v).add T4_10.r.v).add T5_9.l.v) T1_9.r T2_2.l T3_3.r T4_10.r T5_9.l suffix11249 = some suffix11254 := by decide +kernel

private theorem ok_root_3_10_9_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_2.l.v).add T3_3.r.v).add T4_10.r.v).add T5_9.r.v) T1_9.r T2_2.l T3_3.r T4_10.r T5_9.r suffix11254 = some suffix11271 := by decide +kernel

private theorem ok_root_3_10_9_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_2.r.v).add T3_3.l.v).add T4_10.l.v).add T5_9.l.v) T1_9.r T2_2.r T3_3.l T4_10.l T5_9.l suffix11271 = some suffix11271 := by decide +kernel

private theorem ok_root_3_10_9_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_2.r.v).add T3_3.l.v).add T4_10.l.v).add T5_9.r.v) T1_9.r T2_2.r T3_3.l T4_10.l T5_9.r suffix11271 = some suffix11271 := by decide +kernel

private theorem ok_root_3_10_9_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_2.r.v).add T3_3.l.v).add T4_10.r.v).add T5_9.l.v) T1_9.r T2_2.r T3_3.l T4_10.r T5_9.l suffix11271 = some suffix11271 := by decide +kernel

private theorem ok_root_3_10_9_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_2.r.v).add T3_3.l.v).add T4_10.r.v).add T5_9.r.v) T1_9.r T2_2.r T3_3.l T4_10.r T5_9.r suffix11271 = some suffix11272 := by decide +kernel

private theorem ok_root_3_10_9_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_2.r.v).add T3_3.r.v).add T4_10.l.v).add T5_9.l.v) T1_9.r T2_2.r T3_3.r T4_10.l T5_9.l suffix11272 = some suffix11272 := by decide +kernel

private theorem ok_root_3_10_9_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_2.r.v).add T3_3.r.v).add T4_10.l.v).add T5_9.r.v) T1_9.r T2_2.r T3_3.r T4_10.l T5_9.r suffix11272 = some suffix11272 := by decide +kernel

private theorem ok_root_3_10_9_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_2.r.v).add T3_3.r.v).add T4_10.r.v).add T5_9.l.v) T1_9.r T2_2.r T3_3.r T4_10.r T5_9.l suffix11272 = some suffix11273 := by decide +kernel

private theorem ok_root_3_10_9_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_2.r.v).add T3_3.r.v).add T4_10.r.v).add T5_9.r.v) T1_9.r T2_2.r T3_3.r T4_10.r T5_9.r suffix11273 = some suffix11276 := by decide +kernel

private theorem ok_root_3_10_9 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_9.v).add T2_2.v).add T3_3.v).add T4_10.v).add T5_9.v) T1_9 T2_2 T3_3 T4_10 T5_9 suffix9438 = some suffix11276 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_9 T2_2 T3_3 T4_10 T5_9 suffix9439 = some suffix11276
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11235)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11211)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10272)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9685)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9520)
            · exact ok_root_3_10_9_b0
            · exact ok_root_3_10_9_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9828)
            · exact ok_root_3_10_9_b2
            · exact ok_root_3_10_9_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10454)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10308)
            · exact ok_root_3_10_9_b4
            · exact ok_root_3_10_9_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10568)
            · exact ok_root_3_10_9_b6
            · exact ok_root_3_10_9_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11215)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11213)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11212)
            · exact ok_root_3_10_9_b8
            · exact ok_root_3_10_9_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11214)
            · exact ok_root_3_10_9_b10
            · exact ok_root_3_10_9_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11217)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11216)
            · exact ok_root_3_10_9_b12
            · exact ok_root_3_10_9_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11218)
            · exact ok_root_3_10_9_b14
            · exact ok_root_3_10_9_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11271)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11247)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11237)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11236)
            · exact ok_root_3_10_9_b16
            · exact ok_root_3_10_9_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11240)
            · exact ok_root_3_10_9_b18
            · exact ok_root_3_10_9_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11249)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11248)
            · exact ok_root_3_10_9_b20
            · exact ok_root_3_10_9_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11254)
            · exact ok_root_3_10_9_b22
            · exact ok_root_3_10_9_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11272)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11271)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11271)
            · exact ok_root_3_10_9_b24
            · exact ok_root_3_10_9_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11271)
            · exact ok_root_3_10_9_b26
            · exact ok_root_3_10_9_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11272)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11272)
            · exact ok_root_3_10_9_b28
            · exact ok_root_3_10_9_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11273)
            · exact ok_root_3_10_9_b30
            · exact ok_root_3_10_9_b31

private theorem ok_root_3_10_10 : run_root_3_10 T5_10 suffix11276 = some suffix11353 := by decide +kernel

private theorem ok_root_3_10_11 : run_root_3_10 T5_11 suffix11353 = some suffix11354 := by decide +kernel

private theorem ok_root_3_10 : run_root_3 T4_10 suffix9433 = some suffix11354 := by
  have h12 : allH [] run_root_3_10 suffix11354 = some suffix11354 := rfl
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

private theorem ok_root_3_11 : run_root_3 T4_11 suffix11354 = some suffix11427 := by decide +kernel

private theorem ok_root_3 : run_root T3_3 suffix9374 = some suffix11427 := by
  have h12 : allH [] run_root_3 suffix11427 = some suffix11427 := rfl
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

private theorem ok_root_4 : run_root T3_4 suffix11427 = some suffix11613 := by decide +kernel

private theorem ok_root_5 : run_root T3_5 suffix11613 = some suffix11632 := by decide +kernel

private theorem ok_root_6 : run_root T3_6 suffix11632 = some suffix11648 := by decide +kernel

private theorem ok_root_7 : run_root T3_7 suffix11648 = some suffix11680 := by decide +kernel

private theorem ok_root_8 : run_root T3_8 suffix11680 = some suffix11706 := by decide +kernel

private theorem ok_root_9 : run_root T3_9 suffix11706 = some suffix11713 := by decide +kernel

private theorem ok_root_10 : run_root T3_10 suffix11713 = some suffix11720 := by decide +kernel

private theorem ok_root_11 : run_root T3_11 suffix11720 = some suffix11722 := by decide +kernel

private theorem ok_root : top3L cfg t2cfg (leafLH labs2 labT2 408) ((cfg.W0.add T1_9.v).add T2_2.v) T1_9 T2_2 L3 L4 L5 suffix0 = some suffix11722 := by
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
theorem checked : subL cfg t2cfg (leafLH labs2 labT2 408) T1_9 T2_2 L3 L4 L5 hints = true :=
  congrArg Option.isSome ok_root

#print axioms checked
run_cmd do
  for ax in ← Lean.collectAxioms ``checked do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do throwError "unexpected axiom {ax}"

end NoFourMUBs.KernelAtlas.X.SC175.Replay09_02

namespace NoFourMUBs.KernelAtlas.X.SC175
open NoFourMUBs.KernelAtlas
theorem sub2_9_2 : subL cfg t2cfg (leafLH labs2 labT2 408) T1_9 T2_2 L3 L4 L5 hs_9_2 = true := by
  rw [Replay09_02.original]
  exact Replay09_02.checked
#print axioms sub2_9_2
run_cmd do
  for ax in ← Lean.collectAxioms ``sub2_9_2 do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"
end NoFourMUBs.KernelAtlas.X.SC175
