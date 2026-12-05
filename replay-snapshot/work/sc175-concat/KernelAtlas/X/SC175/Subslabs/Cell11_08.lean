import KernelAtlas.X.SC175.ReplaySteps
import KernelAtlas.X.SC175.L2Data
import KernelAtlas.X.SC175.HintData.Cell11_08
import KernelAtlas.Tangent2L
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay11_08
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

private theorem prepend {f : CT → List ℕ → Option (List ℕ)} {v : CT} {vs : List CT} {start next final : List ℕ}
    (first : f v start = some next) (rest : allH vs f next = some final) :
    allH (v::vs) f start = some final := by
  change (f v start).bind (allH vs f) = some final
  rw [first]
  exact rest

private noncomputable def run_root (v : CT) : List ℕ → Option (List ℕ) :=
  top4L cfg t2cfg (leafLH labs2 labT2 408) (((cfg.W0.add T1_11.v).add T2_8.v).add v.v) T1_11 T2_8 v L4 L5

private theorem ok_root_0 : run_root T3_0 suffix0 = some suffix20 := by decide +kernel

private theorem ok_root_1 : run_root T3_1 suffix20 = some suffix73 := by decide +kernel

private noncomputable def run_root_2 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_11.v).add T2_8.v).add T3_2.v).add v.v) T1_11 T2_8 T3_2 v L5

private theorem ok_root_2_0 : run_root_2 T4_0 suffix73 = some suffix75 := by decide +kernel

private theorem ok_root_2_1 : run_root_2 T4_1 suffix75 = some suffix95 := by decide +kernel

private theorem ok_root_2_2 : run_root_2 T4_2 suffix95 = some suffix101 := by decide +kernel

private theorem ok_root_2_3 : run_root_2 T4_3 suffix101 = some suffix104 := by decide +kernel

private theorem ok_root_2_4 : run_root_2 T4_4 suffix104 = some suffix106 := by decide +kernel

private theorem ok_root_2_5 : run_root_2 T4_5 suffix106 = some suffix108 := by decide +kernel

private theorem ok_root_2_6 : run_root_2 T4_6 suffix108 = some suffix125 := by decide +kernel

private noncomputable def run_root_2_7 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_11.v).add T2_8.v).add T3_2.v).add T4_7.v).add v.v) T1_11 T2_8 T3_2 T4_7 v

private theorem ok_root_2_7_0 : run_root_2_7 T5_0 suffix125 = some suffix126 := by decide +kernel

private theorem ok_root_2_7_1 : run_root_2_7 T5_1 suffix126 = some suffix126 := by decide +kernel

private theorem ok_root_2_7_2 : run_root_2_7 T5_2 suffix126 = some suffix126 := by decide +kernel

private theorem ok_root_2_7_3 : run_root_2_7 T5_3 suffix126 = some suffix126 := by decide +kernel

private theorem ok_root_2_7_4 : run_root_2_7 T5_4 suffix126 = some suffix126 := by decide +kernel

private theorem ok_root_2_7_5 : run_root_2_7 T5_5 suffix126 = some suffix126 := by decide +kernel

private theorem ok_root_2_7_6 : run_root_2_7 T5_6 suffix126 = some suffix127 := by decide +kernel

private theorem ok_root_2_7_7 : run_root_2_7 T5_7 suffix127 = some suffix128 := by decide +kernel

private theorem ok_root_2_7_8 : run_root_2_7 T5_8 suffix128 = some suffix129 := by decide +kernel

private theorem ok_root_2_7_9 : run_root_2_7 T5_9 suffix129 = some suffix135 := by decide +kernel

private theorem ok_root_2_7_10_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_8.l.v).add T3_2.l.v).add T4_7.l.v).add T5_10.l.v) T1_11.l T2_8.l T3_2.l T4_7.l T5_10.l suffix136 = some suffix156 := by decide +kernel

private theorem ok_root_2_7_10_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_8.l.v).add T3_2.l.v).add T4_7.l.v).add T5_10.r.v) T1_11.l T2_8.l T3_2.l T4_7.l T5_10.r suffix156 = some suffix204 := by decide +kernel

private theorem ok_root_2_7_10_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_8.l.v).add T3_2.l.v).add T4_7.r.v).add T5_10.l.v) T1_11.l T2_8.l T3_2.l T4_7.r T5_10.l suffix204 = some suffix206 := by decide +kernel

private theorem ok_root_2_7_10_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_8.l.v).add T3_2.l.v).add T4_7.r.v).add T5_10.r.v) T1_11.l T2_8.l T3_2.l T4_7.r T5_10.r suffix206 = some suffix249 := by decide +kernel

private theorem ok_root_2_7_10_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_8.l.v).add T3_2.r.v).add T4_7.l.v).add T5_10.l.v) T1_11.l T2_8.l T3_2.r T4_7.l T5_10.l suffix249 = some suffix371 := by decide +kernel

private theorem ok_root_2_7_10_b5_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.l.v).add T3_2.r.l.v).add T4_7.l.l.v).add T5_10.r.l.v) T1_11.l.l T2_8.l.l T3_2.r.l T4_7.l.l T5_10.r.l suffix372 = some suffix373 := by decide +kernel

private theorem ok_root_2_7_10_b5_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.l.v).add T3_2.r.l.v).add T4_7.l.l.v).add T5_10.r.r.v) T1_11.l.l T2_8.l.l T3_2.r.l T4_7.l.l T5_10.r.r suffix373 = some suffix374 := by decide +kernel

private theorem ok_root_2_7_10_b5_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.l.v).add T3_2.r.l.v).add T4_7.l.r.v).add T5_10.r.l.v) T1_11.l.l T2_8.l.l T3_2.r.l T4_7.l.r T5_10.r.l suffix374 = some suffix407 := by decide +kernel

private theorem ok_root_2_7_10_b5_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.l.v).add T3_2.r.l.v).add T4_7.l.r.v).add T5_10.r.r.v) T1_11.l.l T2_8.l.l T3_2.r.l T4_7.l.r T5_10.r.r suffix407 = some suffix440 := by decide +kernel

private theorem ok_root_2_7_10_b5_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.l.v).add T3_2.r.r.v).add T4_7.l.l.v).add T5_10.r.l.v) T1_11.l.l T2_8.l.l T3_2.r.r T4_7.l.l T5_10.r.l suffix440 = some suffix441 := by decide +kernel

private theorem ok_root_2_7_10_b5_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.l.v).add T3_2.r.r.v).add T4_7.l.l.v).add T5_10.r.r.v) T1_11.l.l T2_8.l.l T3_2.r.r T4_7.l.l T5_10.r.r suffix441 = some suffix442 := by decide +kernel

private theorem ok_root_2_7_10_b5_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.l.v).add T3_2.r.r.v).add T4_7.l.r.v).add T5_10.r.l.v) T1_11.l.l T2_8.l.l T3_2.r.r T4_7.l.r T5_10.r.l suffix442 = some suffix475 := by decide +kernel

private theorem ok_root_2_7_10_b5_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.l.v).add T3_2.r.r.v).add T4_7.l.r.v).add T5_10.r.r.v) T1_11.l.l T2_8.l.l T3_2.r.r T4_7.l.r T5_10.r.r suffix475 = some suffix508 := by decide +kernel

private theorem ok_root_2_7_10_b5_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.r.v).add T3_2.r.l.v).add T4_7.l.l.v).add T5_10.r.l.v) T1_11.l.l T2_8.l.r T3_2.r.l T4_7.l.l T5_10.r.l suffix508 = some suffix509 := by decide +kernel

private theorem ok_root_2_7_10_b5_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.r.v).add T3_2.r.l.v).add T4_7.l.l.v).add T5_10.r.r.v) T1_11.l.l T2_8.l.r T3_2.r.l T4_7.l.l T5_10.r.r suffix509 = some suffix510 := by decide +kernel

private theorem ok_root_2_7_10_b5_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.r.v).add T3_2.r.l.v).add T4_7.l.r.v).add T5_10.r.l.v) T1_11.l.l T2_8.l.r T3_2.r.l T4_7.l.r T5_10.r.l suffix510 = some suffix527 := by decide +kernel

private theorem ok_root_2_7_10_b5_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.r.v).add T3_2.r.l.v).add T4_7.l.r.v).add T5_10.r.r.v) T1_11.l.l T2_8.l.r T3_2.r.l T4_7.l.r T5_10.r.r suffix527 = some suffix528 := by decide +kernel

private theorem ok_root_2_7_10_b5_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.r.v).add T3_2.r.r.v).add T4_7.l.l.v).add T5_10.r.l.v) T1_11.l.l T2_8.l.r T3_2.r.r T4_7.l.l T5_10.r.l suffix528 = some suffix529 := by decide +kernel

private theorem ok_root_2_7_10_b5_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.r.v).add T3_2.r.r.v).add T4_7.l.l.v).add T5_10.r.r.v) T1_11.l.l T2_8.l.r T3_2.r.r T4_7.l.l T5_10.r.r suffix529 = some suffix530 := by decide +kernel

private theorem ok_root_2_7_10_b5_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.r.v).add T3_2.r.r.v).add T4_7.l.r.v).add T5_10.r.l.v) T1_11.l.l T2_8.l.r T3_2.r.r T4_7.l.r T5_10.r.l suffix530 = some suffix555 := by decide +kernel

private theorem ok_root_2_7_10_b5_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.r.v).add T3_2.r.r.v).add T4_7.l.r.v).add T5_10.r.r.v) T1_11.l.l T2_8.l.r T3_2.r.r T4_7.l.r T5_10.r.r suffix555 = some suffix556 := by decide +kernel

private theorem ok_root_2_7_10_b5_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.l.l.v).add T3_2.r.l.v).add T4_7.l.l.v).add T5_10.r.l.v) T1_11.l.r T2_8.l.l T3_2.r.l T4_7.l.l T5_10.r.l suffix556 = some suffix557 := by decide +kernel

private theorem ok_root_2_7_10_b5_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.l.l.v).add T3_2.r.l.v).add T4_7.l.l.v).add T5_10.r.r.v) T1_11.l.r T2_8.l.l T3_2.r.l T4_7.l.l T5_10.r.r suffix557 = some suffix558 := by decide +kernel

private theorem ok_root_2_7_10_b5_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.l.l.v).add T3_2.r.l.v).add T4_7.l.r.v).add T5_10.r.l.v) T1_11.l.r T2_8.l.l T3_2.r.l T4_7.l.r T5_10.r.l suffix558 = some suffix587 := by decide +kernel

private theorem ok_root_2_7_10_b5_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.l.l.v).add T3_2.r.l.v).add T4_7.l.r.v).add T5_10.r.r.v) T1_11.l.r T2_8.l.l T3_2.r.l T4_7.l.r T5_10.r.r suffix587 = some suffix611 := by decide +kernel

private theorem ok_root_2_7_10_b5_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.l.l.v).add T3_2.r.r.v).add T4_7.l.l.v).add T5_10.r.l.v) T1_11.l.r T2_8.l.l T3_2.r.r T4_7.l.l T5_10.r.l suffix611 = some suffix612 := by decide +kernel

private theorem ok_root_2_7_10_b5_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.l.l.v).add T3_2.r.r.v).add T4_7.l.l.v).add T5_10.r.r.v) T1_11.l.r T2_8.l.l T3_2.r.r T4_7.l.l T5_10.r.r suffix612 = some suffix613 := by decide +kernel

private theorem ok_root_2_7_10_b5_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.l.l.v).add T3_2.r.r.v).add T4_7.l.r.v).add T5_10.r.l.v) T1_11.l.r T2_8.l.l T3_2.r.r T4_7.l.r T5_10.r.l suffix613 = some suffix640 := by decide +kernel

private theorem ok_root_2_7_10_b5_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.l.l.v).add T3_2.r.r.v).add T4_7.l.r.v).add T5_10.r.r.v) T1_11.l.r T2_8.l.l T3_2.r.r T4_7.l.r T5_10.r.r suffix640 = some suffix663 := by decide +kernel

private theorem ok_root_2_7_10_b5_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.l.r.v).add T3_2.r.l.v).add T4_7.l.l.v).add T5_10.r.l.v) T1_11.l.r T2_8.l.r T3_2.r.l T4_7.l.l T5_10.r.l suffix663 = some suffix664 := by decide +kernel

private theorem ok_root_2_7_10_b5_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.l.r.v).add T3_2.r.l.v).add T4_7.l.l.v).add T5_10.r.r.v) T1_11.l.r T2_8.l.r T3_2.r.l T4_7.l.l T5_10.r.r suffix664 = some suffix664 := by decide +kernel

private theorem ok_root_2_7_10_b5_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.l.r.v).add T3_2.r.l.v).add T4_7.l.r.v).add T5_10.r.l.v) T1_11.l.r T2_8.l.r T3_2.r.l T4_7.l.r T5_10.r.l suffix664 = some suffix674 := by decide +kernel

private theorem ok_root_2_7_10_b5_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.l.r.v).add T3_2.r.l.v).add T4_7.l.r.v).add T5_10.r.r.v) T1_11.l.r T2_8.l.r T3_2.r.l T4_7.l.r T5_10.r.r suffix674 = some suffix679 := by decide +kernel

private theorem ok_root_2_7_10_b5_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.l.r.v).add T3_2.r.r.v).add T4_7.l.l.v).add T5_10.r.l.v) T1_11.l.r T2_8.l.r T3_2.r.r T4_7.l.l T5_10.r.l suffix679 = some suffix680 := by decide +kernel

private theorem ok_root_2_7_10_b5_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.l.r.v).add T3_2.r.r.v).add T4_7.l.l.v).add T5_10.r.r.v) T1_11.l.r T2_8.l.r T3_2.r.r T4_7.l.l T5_10.r.r suffix680 = some suffix680 := by decide +kernel

private theorem ok_root_2_7_10_b5_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.l.r.v).add T3_2.r.r.v).add T4_7.l.r.v).add T5_10.r.l.v) T1_11.l.r T2_8.l.r T3_2.r.r T4_7.l.r T5_10.r.l suffix680 = some suffix699 := by decide +kernel

private theorem ok_root_2_7_10_b5_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.l.r.v).add T3_2.r.r.v).add T4_7.l.r.v).add T5_10.r.r.v) T1_11.l.r T2_8.l.r T3_2.r.r T4_7.l.r T5_10.r.r suffix699 = some suffix713 := by decide +kernel

private theorem ok_root_2_7_10_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_8.l.v).add T3_2.r.v).add T4_7.l.v).add T5_10.r.v) T1_11.l T2_8.l T3_2.r T4_7.l T5_10.r suffix371 = some suffix713 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_11.l T2_8.l T3_2.r T4_7.l T5_10.r suffix372 = some suffix713
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix556)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix508)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix440)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix374)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix373)
            · exact ok_root_2_7_10_b5_b0
            · exact ok_root_2_7_10_b5_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix407)
            · exact ok_root_2_7_10_b5_b2
            · exact ok_root_2_7_10_b5_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix442)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix441)
            · exact ok_root_2_7_10_b5_b4
            · exact ok_root_2_7_10_b5_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix475)
            · exact ok_root_2_7_10_b5_b6
            · exact ok_root_2_7_10_b5_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix528)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix510)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix509)
            · exact ok_root_2_7_10_b5_b8
            · exact ok_root_2_7_10_b5_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix527)
            · exact ok_root_2_7_10_b5_b10
            · exact ok_root_2_7_10_b5_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix530)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix529)
            · exact ok_root_2_7_10_b5_b12
            · exact ok_root_2_7_10_b5_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix555)
            · exact ok_root_2_7_10_b5_b14
            · exact ok_root_2_7_10_b5_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix663)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix611)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix558)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix557)
            · exact ok_root_2_7_10_b5_b16
            · exact ok_root_2_7_10_b5_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix587)
            · exact ok_root_2_7_10_b5_b18
            · exact ok_root_2_7_10_b5_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix613)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix612)
            · exact ok_root_2_7_10_b5_b20
            · exact ok_root_2_7_10_b5_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix640)
            · exact ok_root_2_7_10_b5_b22
            · exact ok_root_2_7_10_b5_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix679)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix664)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix664)
            · exact ok_root_2_7_10_b5_b24
            · exact ok_root_2_7_10_b5_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix674)
            · exact ok_root_2_7_10_b5_b26
            · exact ok_root_2_7_10_b5_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix680)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix680)
            · exact ok_root_2_7_10_b5_b28
            · exact ok_root_2_7_10_b5_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix699)
            · exact ok_root_2_7_10_b5_b30
            · exact ok_root_2_7_10_b5_b31

private theorem ok_root_2_7_10_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_8.l.v).add T3_2.r.v).add T4_7.r.v).add T5_10.l.v) T1_11.l T2_8.l T3_2.r T4_7.r T5_10.l suffix713 = some suffix855 := by decide +kernel

private theorem ok_root_2_7_10_b7_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.l.v).add T3_2.r.l.v).add T4_7.r.l.v).add T5_10.r.l.v) T1_11.l.l T2_8.l.l T3_2.r.l T4_7.r.l T5_10.r.l suffix856 = some suffix889 := by decide +kernel

private theorem ok_root_2_7_10_b7_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.l.v).add T3_2.r.l.v).add T4_7.r.l.v).add T5_10.r.r.v) T1_11.l.l T2_8.l.l T3_2.r.l T4_7.r.l T5_10.r.r suffix889 = some suffix922 := by decide +kernel

private theorem ok_root_2_7_10_b7_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.l.v).add T3_2.r.l.v).add T4_7.r.r.v).add T5_10.r.l.v) T1_11.l.l T2_8.l.l T3_2.r.l T4_7.r.r T5_10.r.l suffix922 = some suffix951 := by decide +kernel

private theorem ok_root_2_7_10_b7_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.l.v).add T3_2.r.l.v).add T4_7.r.r.v).add T5_10.r.r.v) T1_11.l.l T2_8.l.l T3_2.r.l T4_7.r.r T5_10.r.r suffix951 = some suffix984 := by decide +kernel

private theorem ok_root_2_7_10_b7_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.l.v).add T3_2.r.r.v).add T4_7.r.l.v).add T5_10.r.l.v) T1_11.l.l T2_8.l.l T3_2.r.r T4_7.r.l T5_10.r.l suffix984 = some suffix1017 := by decide +kernel

private theorem ok_root_2_7_10_b7_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.l.v).add T3_2.r.r.v).add T4_7.r.l.v).add T5_10.r.r.v) T1_11.l.l T2_8.l.l T3_2.r.r T4_7.r.l T5_10.r.r suffix1017 = some suffix1050 := by decide +kernel

private theorem ok_root_2_7_10_b7_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.l.v).add T3_2.r.r.v).add T4_7.r.r.v).add T5_10.r.l.v) T1_11.l.l T2_8.l.l T3_2.r.r T4_7.r.r T5_10.r.l suffix1050 = some suffix1083 := by decide +kernel

private theorem ok_root_2_7_10_b7_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.l.v).add T3_2.r.r.v).add T4_7.r.r.v).add T5_10.r.r.v) T1_11.l.l T2_8.l.l T3_2.r.r T4_7.r.r T5_10.r.r suffix1083 = some suffix1116 := by decide +kernel

private theorem ok_root_2_7_10_b7_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.r.v).add T3_2.r.l.v).add T4_7.r.l.v).add T5_10.r.l.v) T1_11.l.l T2_8.l.r T3_2.r.l T4_7.r.l T5_10.r.l suffix1116 = some suffix1141 := by decide +kernel

private theorem ok_root_2_7_10_b7_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.r.v).add T3_2.r.l.v).add T4_7.r.l.v).add T5_10.r.r.v) T1_11.l.l T2_8.l.r T3_2.r.l T4_7.r.l T5_10.r.r suffix1141 = some suffix1166 := by decide +kernel

private theorem ok_root_2_7_10_b7_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.r.v).add T3_2.r.l.v).add T4_7.r.r.v).add T5_10.r.l.v) T1_11.l.l T2_8.l.r T3_2.r.l T4_7.r.r T5_10.r.l suffix1166 = some suffix1167 := by decide +kernel

private theorem ok_root_2_7_10_b7_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.r.v).add T3_2.r.l.v).add T4_7.r.r.v).add T5_10.r.r.v) T1_11.l.l T2_8.l.r T3_2.r.l T4_7.r.r T5_10.r.r suffix1167 = some suffix1192 := by decide +kernel

private theorem ok_root_2_7_10_b7_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.r.v).add T3_2.r.r.v).add T4_7.r.l.v).add T5_10.r.l.v) T1_11.l.l T2_8.l.r T3_2.r.r T4_7.r.l T5_10.r.l suffix1192 = some suffix1225 := by decide +kernel

private theorem ok_root_2_7_10_b7_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.r.v).add T3_2.r.r.v).add T4_7.r.l.v).add T5_10.r.r.v) T1_11.l.l T2_8.l.r T3_2.r.r T4_7.r.l T5_10.r.r suffix1225 = some suffix1258 := by decide +kernel

private theorem ok_root_2_7_10_b7_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.r.v).add T3_2.r.r.v).add T4_7.r.r.v).add T5_10.r.l.v) T1_11.l.l T2_8.l.r T3_2.r.r T4_7.r.r T5_10.r.l suffix1258 = some suffix1291 := by decide +kernel

private theorem ok_root_2_7_10_b7_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.r.v).add T3_2.r.r.v).add T4_7.r.r.v).add T5_10.r.r.v) T1_11.l.l T2_8.l.r T3_2.r.r T4_7.r.r T5_10.r.r suffix1291 = some suffix1324 := by decide +kernel

private theorem ok_root_2_7_10_b7_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.l.l.v).add T3_2.r.l.v).add T4_7.r.l.v).add T5_10.r.l.v) T1_11.l.r T2_8.l.l T3_2.r.l T4_7.r.l T5_10.r.l suffix1324 = some suffix1355 := by decide +kernel

private theorem ok_root_2_7_10_b7_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.l.l.v).add T3_2.r.l.v).add T4_7.r.l.v).add T5_10.r.r.v) T1_11.l.r T2_8.l.l T3_2.r.l T4_7.r.l T5_10.r.r suffix1355 = some suffix1388 := by decide +kernel

private theorem ok_root_2_7_10_b7_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.l.l.v).add T3_2.r.l.v).add T4_7.r.r.v).add T5_10.r.l.v) T1_11.l.r T2_8.l.l T3_2.r.l T4_7.r.r T5_10.r.l suffix1388 = some suffix1399 := by decide +kernel

private theorem ok_root_2_7_10_b7_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.l.l.v).add T3_2.r.l.v).add T4_7.r.r.v).add T5_10.r.r.v) T1_11.l.r T2_8.l.l T3_2.r.l T4_7.r.r T5_10.r.r suffix1399 = some suffix1430 := by decide +kernel

private theorem ok_root_2_7_10_b7_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.l.l.v).add T3_2.r.r.v).add T4_7.r.l.v).add T5_10.r.l.v) T1_11.l.r T2_8.l.l T3_2.r.r T4_7.r.l T5_10.r.l suffix1430 = some suffix1463 := by decide +kernel

private theorem ok_root_2_7_10_b7_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.l.l.v).add T3_2.r.r.v).add T4_7.r.l.v).add T5_10.r.r.v) T1_11.l.r T2_8.l.l T3_2.r.r T4_7.r.l T5_10.r.r suffix1463 = some suffix1496 := by decide +kernel

private theorem ok_root_2_7_10_b7_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.l.l.v).add T3_2.r.r.v).add T4_7.r.r.v).add T5_10.r.l.v) T1_11.l.r T2_8.l.l T3_2.r.r T4_7.r.r T5_10.r.l suffix1496 = some suffix1527 := by decide +kernel

private theorem ok_root_2_7_10_b7_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.l.l.v).add T3_2.r.r.v).add T4_7.r.r.v).add T5_10.r.r.v) T1_11.l.r T2_8.l.l T3_2.r.r T4_7.r.r T5_10.r.r suffix1527 = some suffix1560 := by decide +kernel

private theorem ok_root_2_7_10_b7_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.l.r.v).add T3_2.r.l.v).add T4_7.r.l.v).add T5_10.r.l.v) T1_11.l.r T2_8.l.r T3_2.r.l T4_7.r.l T5_10.r.l suffix1560 = some suffix1577 := by decide +kernel

private theorem ok_root_2_7_10_b7_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.l.r.v).add T3_2.r.l.v).add T4_7.r.l.v).add T5_10.r.r.v) T1_11.l.r T2_8.l.r T3_2.r.l T4_7.r.l T5_10.r.r suffix1577 = some suffix1600 := by decide +kernel

private theorem ok_root_2_7_10_b7_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.l.r.v).add T3_2.r.l.v).add T4_7.r.r.v).add T5_10.r.l.v) T1_11.l.r T2_8.l.r T3_2.r.l T4_7.r.r T5_10.r.l suffix1600 = some suffix1605 := by decide +kernel

private theorem ok_root_2_7_10_b7_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.l.r.v).add T3_2.r.l.v).add T4_7.r.r.v).add T5_10.r.r.v) T1_11.l.r T2_8.l.r T3_2.r.l T4_7.r.r T5_10.r.r suffix1605 = some suffix1626 := by decide +kernel

private theorem ok_root_2_7_10_b7_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.l.r.v).add T3_2.r.r.v).add T4_7.r.l.v).add T5_10.r.l.v) T1_11.l.r T2_8.l.r T3_2.r.r T4_7.r.l T5_10.r.l suffix1626 = some suffix1659 := by decide +kernel

private theorem ok_root_2_7_10_b7_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.l.r.v).add T3_2.r.r.v).add T4_7.r.l.v).add T5_10.r.r.v) T1_11.l.r T2_8.l.r T3_2.r.r T4_7.r.l T5_10.r.r suffix1659 = some suffix1692 := by decide +kernel

private theorem ok_root_2_7_10_b7_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.l.r.v).add T3_2.r.r.v).add T4_7.r.r.v).add T5_10.r.l.v) T1_11.l.r T2_8.l.r T3_2.r.r T4_7.r.r T5_10.r.l suffix1692 = some suffix1721 := by decide +kernel

private theorem ok_root_2_7_10_b7_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.l.r.v).add T3_2.r.r.v).add T4_7.r.r.v).add T5_10.r.r.v) T1_11.l.r T2_8.l.r T3_2.r.r T4_7.r.r T5_10.r.r suffix1721 = some suffix1754 := by decide +kernel

private theorem ok_root_2_7_10_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_8.l.v).add T3_2.r.v).add T4_7.r.v).add T5_10.r.v) T1_11.l T2_8.l T3_2.r T4_7.r T5_10.r suffix855 = some suffix1754 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_11.l T2_8.l T3_2.r T4_7.r T5_10.r suffix856 = some suffix1754
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1324)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1116)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix984)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix922)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix889)
            · exact ok_root_2_7_10_b7_b0
            · exact ok_root_2_7_10_b7_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix951)
            · exact ok_root_2_7_10_b7_b2
            · exact ok_root_2_7_10_b7_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1050)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1017)
            · exact ok_root_2_7_10_b7_b4
            · exact ok_root_2_7_10_b7_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1083)
            · exact ok_root_2_7_10_b7_b6
            · exact ok_root_2_7_10_b7_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1192)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1166)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1141)
            · exact ok_root_2_7_10_b7_b8
            · exact ok_root_2_7_10_b7_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1167)
            · exact ok_root_2_7_10_b7_b10
            · exact ok_root_2_7_10_b7_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1258)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1225)
            · exact ok_root_2_7_10_b7_b12
            · exact ok_root_2_7_10_b7_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1291)
            · exact ok_root_2_7_10_b7_b14
            · exact ok_root_2_7_10_b7_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1560)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1430)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1388)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1355)
            · exact ok_root_2_7_10_b7_b16
            · exact ok_root_2_7_10_b7_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1399)
            · exact ok_root_2_7_10_b7_b18
            · exact ok_root_2_7_10_b7_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1496)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1463)
            · exact ok_root_2_7_10_b7_b20
            · exact ok_root_2_7_10_b7_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1527)
            · exact ok_root_2_7_10_b7_b22
            · exact ok_root_2_7_10_b7_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1626)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1600)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1577)
            · exact ok_root_2_7_10_b7_b24
            · exact ok_root_2_7_10_b7_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1605)
            · exact ok_root_2_7_10_b7_b26
            · exact ok_root_2_7_10_b7_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1692)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1659)
            · exact ok_root_2_7_10_b7_b28
            · exact ok_root_2_7_10_b7_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1721)
            · exact ok_root_2_7_10_b7_b30
            · exact ok_root_2_7_10_b7_b31

private theorem ok_root_2_7_10_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_8.r.v).add T3_2.l.v).add T4_7.l.v).add T5_10.l.v) T1_11.l T2_8.r T3_2.l T4_7.l T5_10.l suffix1754 = some suffix1755 := by decide +kernel

private theorem ok_root_2_7_10_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_8.r.v).add T3_2.l.v).add T4_7.l.v).add T5_10.r.v) T1_11.l T2_8.r T3_2.l T4_7.l T5_10.r suffix1755 = some suffix1756 := by decide +kernel

private theorem ok_root_2_7_10_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_8.r.v).add T3_2.l.v).add T4_7.r.v).add T5_10.l.v) T1_11.l T2_8.r T3_2.l T4_7.r T5_10.l suffix1756 = some suffix1756 := by decide +kernel

private theorem ok_root_2_7_10_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_8.r.v).add T3_2.l.v).add T4_7.r.v).add T5_10.r.v) T1_11.l T2_8.r T3_2.l T4_7.r T5_10.r suffix1756 = some suffix1757 := by decide +kernel

private theorem ok_root_2_7_10_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_8.r.v).add T3_2.r.v).add T4_7.l.v).add T5_10.l.v) T1_11.l T2_8.r T3_2.r T4_7.l T5_10.l suffix1757 = some suffix1760 := by decide +kernel

private theorem ok_root_2_7_10_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_8.r.v).add T3_2.r.v).add T4_7.l.v).add T5_10.r.v) T1_11.l T2_8.r T3_2.r T4_7.l T5_10.r suffix1760 = some suffix1769 := by decide +kernel

private theorem ok_root_2_7_10_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_8.r.v).add T3_2.r.v).add T4_7.r.v).add T5_10.l.v) T1_11.l T2_8.r T3_2.r T4_7.r T5_10.l suffix1769 = some suffix1774 := by decide +kernel

private theorem ok_root_2_7_10_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_8.r.v).add T3_2.r.v).add T4_7.r.v).add T5_10.r.v) T1_11.l T2_8.r T3_2.r T4_7.r T5_10.r suffix1774 = some suffix1898 := by decide +kernel

private theorem ok_root_2_7_10_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_8.l.v).add T3_2.l.v).add T4_7.l.v).add T5_10.l.v) T1_11.r T2_8.l T3_2.l T4_7.l T5_10.l suffix1898 = some suffix1899 := by decide +kernel

private theorem ok_root_2_7_10_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_8.l.v).add T3_2.l.v).add T4_7.l.v).add T5_10.r.v) T1_11.r T2_8.l T3_2.l T4_7.l T5_10.r suffix1899 = some suffix1900 := by decide +kernel

private theorem ok_root_2_7_10_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_8.l.v).add T3_2.l.v).add T4_7.r.v).add T5_10.l.v) T1_11.r T2_8.l T3_2.l T4_7.r T5_10.l suffix1900 = some suffix1900 := by decide +kernel

private theorem ok_root_2_7_10_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_8.l.v).add T3_2.l.v).add T4_7.r.v).add T5_10.r.v) T1_11.r T2_8.l T3_2.l T4_7.r T5_10.r suffix1900 = some suffix1904 := by decide +kernel

private theorem ok_root_2_7_10_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_8.l.v).add T3_2.r.v).add T4_7.l.v).add T5_10.l.v) T1_11.r T2_8.l T3_2.r T4_7.l T5_10.l suffix1904 = some suffix1908 := by decide +kernel

private theorem ok_root_2_7_10_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_8.l.v).add T3_2.r.v).add T4_7.l.v).add T5_10.r.v) T1_11.r T2_8.l T3_2.r T4_7.l T5_10.r suffix1908 = some suffix1917 := by decide +kernel

private theorem ok_root_2_7_10_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_8.l.v).add T3_2.r.v).add T4_7.r.v).add T5_10.l.v) T1_11.r T2_8.l T3_2.r T4_7.r T5_10.l suffix1917 = some suffix1923 := by decide +kernel

private theorem ok_root_2_7_10_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_8.l.v).add T3_2.r.v).add T4_7.r.v).add T5_10.r.v) T1_11.r T2_8.l T3_2.r T4_7.r T5_10.r suffix1923 = some suffix2073 := by decide +kernel

private theorem ok_root_2_7_10_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_8.r.v).add T3_2.l.v).add T4_7.l.v).add T5_10.l.v) T1_11.r T2_8.r T3_2.l T4_7.l T5_10.l suffix2073 = some suffix2073 := by decide +kernel

private theorem ok_root_2_7_10_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_8.r.v).add T3_2.l.v).add T4_7.l.v).add T5_10.r.v) T1_11.r T2_8.r T3_2.l T4_7.l T5_10.r suffix2073 = some suffix2073 := by decide +kernel

private theorem ok_root_2_7_10_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_8.r.v).add T3_2.l.v).add T4_7.r.v).add T5_10.l.v) T1_11.r T2_8.r T3_2.l T4_7.r T5_10.l suffix2073 = some suffix2073 := by decide +kernel

private theorem ok_root_2_7_10_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_8.r.v).add T3_2.l.v).add T4_7.r.v).add T5_10.r.v) T1_11.r T2_8.r T3_2.l T4_7.r T5_10.r suffix2073 = some suffix2073 := by decide +kernel

private theorem ok_root_2_7_10_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_8.r.v).add T3_2.r.v).add T4_7.l.v).add T5_10.l.v) T1_11.r T2_8.r T3_2.r T4_7.l T5_10.l suffix2073 = some suffix2074 := by decide +kernel

private theorem ok_root_2_7_10_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_8.r.v).add T3_2.r.v).add T4_7.l.v).add T5_10.r.v) T1_11.r T2_8.r T3_2.r T4_7.l T5_10.r suffix2074 = some suffix2077 := by decide +kernel

private theorem ok_root_2_7_10_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_8.r.v).add T3_2.r.v).add T4_7.r.v).add T5_10.l.v) T1_11.r T2_8.r T3_2.r T4_7.r T5_10.l suffix2077 = some suffix2079 := by decide +kernel

private theorem ok_root_2_7_10_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_8.r.v).add T3_2.r.v).add T4_7.r.v).add T5_10.r.v) T1_11.r T2_8.r T3_2.r T4_7.r T5_10.r suffix2079 = some suffix2092 := by decide +kernel

private theorem ok_root_2_7_10 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_11.v).add T2_8.v).add T3_2.v).add T4_7.v).add T5_10.v) T1_11 T2_8 T3_2 T4_7 T5_10 suffix135 = some suffix2092 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_11 T2_8 T3_2 T4_7 T5_10 suffix136 = some suffix2092
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1898)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1754)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix249)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix204)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix156)
            · exact ok_root_2_7_10_b0
            · exact ok_root_2_7_10_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix206)
            · exact ok_root_2_7_10_b2
            · exact ok_root_2_7_10_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix713)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix371)
            · exact ok_root_2_7_10_b4
            · exact ok_root_2_7_10_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix855)
            · exact ok_root_2_7_10_b6
            · exact ok_root_2_7_10_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1757)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1756)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1755)
            · exact ok_root_2_7_10_b8
            · exact ok_root_2_7_10_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1756)
            · exact ok_root_2_7_10_b10
            · exact ok_root_2_7_10_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1769)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1760)
            · exact ok_root_2_7_10_b12
            · exact ok_root_2_7_10_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1774)
            · exact ok_root_2_7_10_b14
            · exact ok_root_2_7_10_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2073)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1904)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1900)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1899)
            · exact ok_root_2_7_10_b16
            · exact ok_root_2_7_10_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1900)
            · exact ok_root_2_7_10_b18
            · exact ok_root_2_7_10_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1917)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1908)
            · exact ok_root_2_7_10_b20
            · exact ok_root_2_7_10_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1923)
            · exact ok_root_2_7_10_b22
            · exact ok_root_2_7_10_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2073)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2073)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2073)
            · exact ok_root_2_7_10_b24
            · exact ok_root_2_7_10_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2073)
            · exact ok_root_2_7_10_b26
            · exact ok_root_2_7_10_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2077)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2074)
            · exact ok_root_2_7_10_b28
            · exact ok_root_2_7_10_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2079)
            · exact ok_root_2_7_10_b30
            · exact ok_root_2_7_10_b31

private theorem ok_root_2_7_11_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_8.l.v).add T3_2.l.v).add T4_7.l.v).add T5_11.l.v) T1_11.l T2_8.l T3_2.l T4_7.l T5_11.l suffix2093 = some suffix2094 := by decide +kernel

private theorem ok_root_2_7_11_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_8.l.v).add T3_2.l.v).add T4_7.l.v).add T5_11.r.v) T1_11.l T2_8.l T3_2.l T4_7.l T5_11.r suffix2094 = some suffix2094 := by decide +kernel

private theorem ok_root_2_7_11_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_8.l.v).add T3_2.l.v).add T4_7.r.v).add T5_11.l.v) T1_11.l T2_8.l T3_2.l T4_7.r T5_11.l suffix2094 = some suffix2106 := by decide +kernel

private theorem ok_root_2_7_11_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_8.l.v).add T3_2.l.v).add T4_7.r.v).add T5_11.r.v) T1_11.l T2_8.l T3_2.l T4_7.r T5_11.r suffix2106 = some suffix2107 := by decide +kernel

private theorem ok_root_2_7_11_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_8.l.v).add T3_2.r.v).add T4_7.l.v).add T5_11.l.v) T1_11.l T2_8.l T3_2.r T4_7.l T5_11.l suffix2107 = some suffix2119 := by decide +kernel

private theorem ok_root_2_7_11_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_8.l.v).add T3_2.r.v).add T4_7.l.v).add T5_11.r.v) T1_11.l T2_8.l T3_2.r T4_7.l T5_11.r suffix2119 = some suffix2120 := by decide +kernel

private theorem ok_root_2_7_11_b6_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.l.v).add T3_2.r.l.v).add T4_7.r.l.v).add T5_11.l.l.v) T1_11.l.l T2_8.l.l T3_2.r.l T4_7.r.l T5_11.l.l suffix2121 = some suffix2154 := by decide +kernel

private theorem ok_root_2_7_11_b6_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.l.v).add T3_2.r.l.v).add T4_7.r.l.v).add T5_11.l.r.v) T1_11.l.l T2_8.l.l T3_2.r.l T4_7.r.l T5_11.l.r suffix2154 = some suffix2155 := by decide +kernel

private theorem ok_root_2_7_11_b6_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.l.v).add T3_2.r.l.v).add T4_7.r.r.v).add T5_11.l.l.v) T1_11.l.l T2_8.l.l T3_2.r.l T4_7.r.r T5_11.l.l suffix2155 = some suffix2188 := by decide +kernel

private theorem ok_root_2_7_11_b6_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.l.v).add T3_2.r.l.v).add T4_7.r.r.v).add T5_11.l.r.v) T1_11.l.l T2_8.l.l T3_2.r.l T4_7.r.r T5_11.l.r suffix2188 = some suffix2189 := by decide +kernel

private theorem ok_root_2_7_11_b6_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.l.v).add T3_2.r.r.v).add T4_7.r.l.v).add T5_11.l.l.v) T1_11.l.l T2_8.l.l T3_2.r.r T4_7.r.l T5_11.l.l suffix2189 = some suffix2222 := by decide +kernel

private theorem ok_root_2_7_11_b6_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.l.v).add T3_2.r.r.v).add T4_7.r.l.v).add T5_11.l.r.v) T1_11.l.l T2_8.l.l T3_2.r.r T4_7.r.l T5_11.l.r suffix2222 = some suffix2223 := by decide +kernel

private theorem ok_root_2_7_11_b6_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.l.v).add T3_2.r.r.v).add T4_7.r.r.v).add T5_11.l.l.v) T1_11.l.l T2_8.l.l T3_2.r.r T4_7.r.r T5_11.l.l suffix2223 = some suffix2256 := by decide +kernel

private theorem ok_root_2_7_11_b6_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.l.v).add T3_2.r.r.v).add T4_7.r.r.v).add T5_11.l.r.v) T1_11.l.l T2_8.l.l T3_2.r.r T4_7.r.r T5_11.l.r suffix2256 = some suffix2289 := by decide +kernel

private theorem ok_root_2_7_11_b6_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.r.v).add T3_2.r.l.v).add T4_7.r.l.v).add T5_11.l.l.v) T1_11.l.l T2_8.l.r T3_2.r.l T4_7.r.l T5_11.l.l suffix2289 = some suffix2290 := by decide +kernel

private theorem ok_root_2_7_11_b6_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.r.v).add T3_2.r.l.v).add T4_7.r.l.v).add T5_11.l.r.v) T1_11.l.l T2_8.l.r T3_2.r.l T4_7.r.l T5_11.l.r suffix2290 = some suffix2291 := by decide +kernel

private theorem ok_root_2_7_11_b6_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.r.v).add T3_2.r.l.v).add T4_7.r.r.v).add T5_11.l.l.v) T1_11.l.l T2_8.l.r T3_2.r.l T4_7.r.r T5_11.l.l suffix2291 = some suffix2292 := by decide +kernel

private theorem ok_root_2_7_11_b6_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.r.v).add T3_2.r.l.v).add T4_7.r.r.v).add T5_11.l.r.v) T1_11.l.l T2_8.l.r T3_2.r.l T4_7.r.r T5_11.l.r suffix2292 = some suffix2293 := by decide +kernel

private theorem ok_root_2_7_11_b6_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.r.v).add T3_2.r.r.v).add T4_7.r.l.v).add T5_11.l.l.v) T1_11.l.l T2_8.l.r T3_2.r.r T4_7.r.l T5_11.l.l suffix2293 = some suffix2294 := by decide +kernel

private theorem ok_root_2_7_11_b6_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.r.v).add T3_2.r.r.v).add T4_7.r.l.v).add T5_11.l.r.v) T1_11.l.l T2_8.l.r T3_2.r.r T4_7.r.l T5_11.l.r suffix2294 = some suffix2295 := by decide +kernel

private theorem ok_root_2_7_11_b6_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.r.v).add T3_2.r.r.v).add T4_7.r.r.v).add T5_11.l.l.v) T1_11.l.l T2_8.l.r T3_2.r.r T4_7.r.r T5_11.l.l suffix2295 = some suffix2328 := by decide +kernel

private theorem ok_root_2_7_11_b6_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.r.v).add T3_2.r.r.v).add T4_7.r.r.v).add T5_11.l.r.v) T1_11.l.l T2_8.l.r T3_2.r.r T4_7.r.r T5_11.l.r suffix2328 = some suffix2329 := by decide +kernel

private theorem ok_root_2_7_11_b6_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.l.l.v).add T3_2.r.l.v).add T4_7.r.l.v).add T5_11.l.l.v) T1_11.l.r T2_8.l.l T3_2.r.l T4_7.r.l T5_11.l.l suffix2329 = some suffix2330 := by decide +kernel

private theorem ok_root_2_7_11_b6_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.l.l.v).add T3_2.r.l.v).add T4_7.r.l.v).add T5_11.l.r.v) T1_11.l.r T2_8.l.l T3_2.r.l T4_7.r.l T5_11.l.r suffix2330 = some suffix2331 := by decide +kernel

private theorem ok_root_2_7_11_b6_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.l.l.v).add T3_2.r.l.v).add T4_7.r.r.v).add T5_11.l.l.v) T1_11.l.r T2_8.l.l T3_2.r.l T4_7.r.r T5_11.l.l suffix2331 = some suffix2362 := by decide +kernel

private theorem ok_root_2_7_11_b6_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.l.l.v).add T3_2.r.l.v).add T4_7.r.r.v).add T5_11.l.r.v) T1_11.l.r T2_8.l.l T3_2.r.l T4_7.r.r T5_11.l.r suffix2362 = some suffix2363 := by decide +kernel

private theorem ok_root_2_7_11_b6_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.l.l.v).add T3_2.r.r.v).add T4_7.r.l.v).add T5_11.l.l.v) T1_11.l.r T2_8.l.l T3_2.r.r T4_7.r.l T5_11.l.l suffix2363 = some suffix2395 := by decide +kernel

private theorem ok_root_2_7_11_b6_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.l.l.v).add T3_2.r.r.v).add T4_7.r.l.v).add T5_11.l.r.v) T1_11.l.r T2_8.l.l T3_2.r.r T4_7.r.l T5_11.l.r suffix2395 = some suffix2396 := by decide +kernel

private theorem ok_root_2_7_11_b6_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.l.l.v).add T3_2.r.r.v).add T4_7.r.r.v).add T5_11.l.l.v) T1_11.l.r T2_8.l.l T3_2.r.r T4_7.r.r T5_11.l.l suffix2396 = some suffix2429 := by decide +kernel

private theorem ok_root_2_7_11_b6_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.l.l.v).add T3_2.r.r.v).add T4_7.r.r.v).add T5_11.l.r.v) T1_11.l.r T2_8.l.l T3_2.r.r T4_7.r.r T5_11.l.r suffix2429 = some suffix2430 := by decide +kernel

private theorem ok_root_2_7_11_b6_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.l.r.v).add T3_2.r.l.v).add T4_7.r.l.v).add T5_11.l.l.v) T1_11.l.r T2_8.l.r T3_2.r.l T4_7.r.l T5_11.l.l suffix2430 = some suffix2431 := by decide +kernel

private theorem ok_root_2_7_11_b6_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.l.r.v).add T3_2.r.l.v).add T4_7.r.l.v).add T5_11.l.r.v) T1_11.l.r T2_8.l.r T3_2.r.l T4_7.r.l T5_11.l.r suffix2431 = some suffix2432 := by decide +kernel

private theorem ok_root_2_7_11_b6_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.l.r.v).add T3_2.r.l.v).add T4_7.r.r.v).add T5_11.l.l.v) T1_11.l.r T2_8.l.r T3_2.r.l T4_7.r.r T5_11.l.l suffix2432 = some suffix2433 := by decide +kernel

private theorem ok_root_2_7_11_b6_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.l.r.v).add T3_2.r.l.v).add T4_7.r.r.v).add T5_11.l.r.v) T1_11.l.r T2_8.l.r T3_2.r.l T4_7.r.r T5_11.l.r suffix2433 = some suffix2434 := by decide +kernel

private theorem ok_root_2_7_11_b6_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.l.r.v).add T3_2.r.r.v).add T4_7.r.l.v).add T5_11.l.l.v) T1_11.l.r T2_8.l.r T3_2.r.r T4_7.r.l T5_11.l.l suffix2434 = some suffix2459 := by decide +kernel

private theorem ok_root_2_7_11_b6_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.l.r.v).add T3_2.r.r.v).add T4_7.r.l.v).add T5_11.l.r.v) T1_11.l.r T2_8.l.r T3_2.r.r T4_7.r.l T5_11.l.r suffix2459 = some suffix2460 := by decide +kernel

private theorem ok_root_2_7_11_b6_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.l.r.v).add T3_2.r.r.v).add T4_7.r.r.v).add T5_11.l.l.v) T1_11.l.r T2_8.l.r T3_2.r.r T4_7.r.r T5_11.l.l suffix2460 = some suffix2493 := by decide +kernel

private theorem ok_root_2_7_11_b6_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.l.r.v).add T3_2.r.r.v).add T4_7.r.r.v).add T5_11.l.r.v) T1_11.l.r T2_8.l.r T3_2.r.r T4_7.r.r T5_11.l.r suffix2493 = some suffix2494 := by decide +kernel

private theorem ok_root_2_7_11_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_8.l.v).add T3_2.r.v).add T4_7.r.v).add T5_11.l.v) T1_11.l T2_8.l T3_2.r T4_7.r T5_11.l suffix2120 = some suffix2494 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_11.l T2_8.l T3_2.r T4_7.r T5_11.l suffix2121 = some suffix2494
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2329)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2289)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2189)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2155)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2154)
            · exact ok_root_2_7_11_b6_b0
            · exact ok_root_2_7_11_b6_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2188)
            · exact ok_root_2_7_11_b6_b2
            · exact ok_root_2_7_11_b6_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2223)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2222)
            · exact ok_root_2_7_11_b6_b4
            · exact ok_root_2_7_11_b6_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2256)
            · exact ok_root_2_7_11_b6_b6
            · exact ok_root_2_7_11_b6_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2293)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2291)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2290)
            · exact ok_root_2_7_11_b6_b8
            · exact ok_root_2_7_11_b6_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2292)
            · exact ok_root_2_7_11_b6_b10
            · exact ok_root_2_7_11_b6_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2295)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2294)
            · exact ok_root_2_7_11_b6_b12
            · exact ok_root_2_7_11_b6_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2328)
            · exact ok_root_2_7_11_b6_b14
            · exact ok_root_2_7_11_b6_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2430)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2363)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2331)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2330)
            · exact ok_root_2_7_11_b6_b16
            · exact ok_root_2_7_11_b6_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2362)
            · exact ok_root_2_7_11_b6_b18
            · exact ok_root_2_7_11_b6_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2396)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2395)
            · exact ok_root_2_7_11_b6_b20
            · exact ok_root_2_7_11_b6_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2429)
            · exact ok_root_2_7_11_b6_b22
            · exact ok_root_2_7_11_b6_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2434)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2432)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2431)
            · exact ok_root_2_7_11_b6_b24
            · exact ok_root_2_7_11_b6_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2433)
            · exact ok_root_2_7_11_b6_b26
            · exact ok_root_2_7_11_b6_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2460)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2459)
            · exact ok_root_2_7_11_b6_b28
            · exact ok_root_2_7_11_b6_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2493)
            · exact ok_root_2_7_11_b6_b30
            · exact ok_root_2_7_11_b6_b31

private theorem ok_root_2_7_11_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_8.l.v).add T3_2.r.v).add T4_7.r.v).add T5_11.r.v) T1_11.l T2_8.l T3_2.r T4_7.r T5_11.r suffix2494 = some suffix2502 := by decide +kernel

private theorem ok_root_2_7_11_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_8.r.v).add T3_2.l.v).add T4_7.l.v).add T5_11.l.v) T1_11.l T2_8.r T3_2.l T4_7.l T5_11.l suffix2502 = some suffix2502 := by decide +kernel

private theorem ok_root_2_7_11_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_8.r.v).add T3_2.l.v).add T4_7.l.v).add T5_11.r.v) T1_11.l T2_8.r T3_2.l T4_7.l T5_11.r suffix2502 = some suffix2502 := by decide +kernel

private theorem ok_root_2_7_11_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_8.r.v).add T3_2.l.v).add T4_7.r.v).add T5_11.l.v) T1_11.l T2_8.r T3_2.l T4_7.r T5_11.l suffix2502 = some suffix2503 := by decide +kernel

private theorem ok_root_2_7_11_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_8.r.v).add T3_2.l.v).add T4_7.r.v).add T5_11.r.v) T1_11.l T2_8.r T3_2.l T4_7.r T5_11.r suffix2503 = some suffix2503 := by decide +kernel

private theorem ok_root_2_7_11_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_8.r.v).add T3_2.r.v).add T4_7.l.v).add T5_11.l.v) T1_11.l T2_8.r T3_2.r T4_7.l T5_11.l suffix2503 = some suffix2504 := by decide +kernel

private theorem ok_root_2_7_11_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_8.r.v).add T3_2.r.v).add T4_7.l.v).add T5_11.r.v) T1_11.l T2_8.r T3_2.r T4_7.l T5_11.r suffix2504 = some suffix2504 := by decide +kernel

private theorem ok_root_2_7_11_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_8.r.v).add T3_2.r.v).add T4_7.r.v).add T5_11.l.v) T1_11.l T2_8.r T3_2.r T4_7.r T5_11.l suffix2504 = some suffix2518 := by decide +kernel

private theorem ok_root_2_7_11_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_8.r.v).add T3_2.r.v).add T4_7.r.v).add T5_11.r.v) T1_11.l T2_8.r T3_2.r T4_7.r T5_11.r suffix2518 = some suffix2519 := by decide +kernel

private theorem ok_root_2_7_11_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_8.l.v).add T3_2.l.v).add T4_7.l.v).add T5_11.l.v) T1_11.r T2_8.l T3_2.l T4_7.l T5_11.l suffix2519 = some suffix2520 := by decide +kernel

private theorem ok_root_2_7_11_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_8.l.v).add T3_2.l.v).add T4_7.l.v).add T5_11.r.v) T1_11.r T2_8.l T3_2.l T4_7.l T5_11.r suffix2520 = some suffix2520 := by decide +kernel

private theorem ok_root_2_7_11_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_8.l.v).add T3_2.l.v).add T4_7.r.v).add T5_11.l.v) T1_11.r T2_8.l T3_2.l T4_7.r T5_11.l suffix2520 = some suffix2521 := by decide +kernel

private theorem ok_root_2_7_11_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_8.l.v).add T3_2.l.v).add T4_7.r.v).add T5_11.r.v) T1_11.r T2_8.l T3_2.l T4_7.r T5_11.r suffix2521 = some suffix2521 := by decide +kernel

private theorem ok_root_2_7_11_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_8.l.v).add T3_2.r.v).add T4_7.l.v).add T5_11.l.v) T1_11.r T2_8.l T3_2.r T4_7.l T5_11.l suffix2521 = some suffix2522 := by decide +kernel

private theorem ok_root_2_7_11_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_8.l.v).add T3_2.r.v).add T4_7.l.v).add T5_11.r.v) T1_11.r T2_8.l T3_2.r T4_7.l T5_11.r suffix2522 = some suffix2522 := by decide +kernel

private theorem ok_root_2_7_11_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_8.l.v).add T3_2.r.v).add T4_7.r.v).add T5_11.l.v) T1_11.r T2_8.l T3_2.r T4_7.r T5_11.l suffix2522 = some suffix2538 := by decide +kernel

private theorem ok_root_2_7_11_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_8.l.v).add T3_2.r.v).add T4_7.r.v).add T5_11.r.v) T1_11.r T2_8.l T3_2.r T4_7.r T5_11.r suffix2538 = some suffix2539 := by decide +kernel

private theorem ok_root_2_7_11_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_8.r.v).add T3_2.l.v).add T4_7.l.v).add T5_11.l.v) T1_11.r T2_8.r T3_2.l T4_7.l T5_11.l suffix2539 = some suffix2539 := by decide +kernel

private theorem ok_root_2_7_11_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_8.r.v).add T3_2.l.v).add T4_7.l.v).add T5_11.r.v) T1_11.r T2_8.r T3_2.l T4_7.l T5_11.r suffix2539 = some suffix2539 := by decide +kernel

private theorem ok_root_2_7_11_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_8.r.v).add T3_2.l.v).add T4_7.r.v).add T5_11.l.v) T1_11.r T2_8.r T3_2.l T4_7.r T5_11.l suffix2539 = some suffix2539 := by decide +kernel

private theorem ok_root_2_7_11_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_8.r.v).add T3_2.l.v).add T4_7.r.v).add T5_11.r.v) T1_11.r T2_8.r T3_2.l T4_7.r T5_11.r suffix2539 = some suffix2539 := by decide +kernel

private theorem ok_root_2_7_11_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_8.r.v).add T3_2.r.v).add T4_7.l.v).add T5_11.l.v) T1_11.r T2_8.r T3_2.r T4_7.l T5_11.l suffix2539 = some suffix2540 := by decide +kernel

private theorem ok_root_2_7_11_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_8.r.v).add T3_2.r.v).add T4_7.l.v).add T5_11.r.v) T1_11.r T2_8.r T3_2.r T4_7.l T5_11.r suffix2540 = some suffix2540 := by decide +kernel

private theorem ok_root_2_7_11_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_8.r.v).add T3_2.r.v).add T4_7.r.v).add T5_11.l.v) T1_11.r T2_8.r T3_2.r T4_7.r T5_11.l suffix2540 = some suffix2544 := by decide +kernel

private theorem ok_root_2_7_11_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_8.r.v).add T3_2.r.v).add T4_7.r.v).add T5_11.r.v) T1_11.r T2_8.r T3_2.r T4_7.r T5_11.r suffix2544 = some suffix2545 := by decide +kernel

private theorem ok_root_2_7_11 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_11.v).add T2_8.v).add T3_2.v).add T4_7.v).add T5_11.v) T1_11 T2_8 T3_2 T4_7 T5_11 suffix2092 = some suffix2545 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_11 T2_8 T3_2 T4_7 T5_11 suffix2093 = some suffix2545
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2519)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2502)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2107)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2094)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2094)
            · exact ok_root_2_7_11_b0
            · exact ok_root_2_7_11_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2106)
            · exact ok_root_2_7_11_b2
            · exact ok_root_2_7_11_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2120)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2119)
            · exact ok_root_2_7_11_b4
            · exact ok_root_2_7_11_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2494)
            · exact ok_root_2_7_11_b6
            · exact ok_root_2_7_11_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2503)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2502)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2502)
            · exact ok_root_2_7_11_b8
            · exact ok_root_2_7_11_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2503)
            · exact ok_root_2_7_11_b10
            · exact ok_root_2_7_11_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2504)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2504)
            · exact ok_root_2_7_11_b12
            · exact ok_root_2_7_11_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2518)
            · exact ok_root_2_7_11_b14
            · exact ok_root_2_7_11_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2539)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2521)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2520)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2520)
            · exact ok_root_2_7_11_b16
            · exact ok_root_2_7_11_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2521)
            · exact ok_root_2_7_11_b18
            · exact ok_root_2_7_11_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2522)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2522)
            · exact ok_root_2_7_11_b20
            · exact ok_root_2_7_11_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2538)
            · exact ok_root_2_7_11_b22
            · exact ok_root_2_7_11_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2539)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2539)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2539)
            · exact ok_root_2_7_11_b24
            · exact ok_root_2_7_11_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2539)
            · exact ok_root_2_7_11_b26
            · exact ok_root_2_7_11_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2540)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2540)
            · exact ok_root_2_7_11_b28
            · exact ok_root_2_7_11_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2544)
            · exact ok_root_2_7_11_b30
            · exact ok_root_2_7_11_b31

private theorem ok_root_2_7 : run_root_2 T4_7 suffix125 = some suffix2545 := by
  have h12 : allH [] run_root_2_7 suffix2545 = some suffix2545 := rfl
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
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_11.v).add T2_8.v).add T3_2.v).add T4_8.v).add v.v) T1_11 T2_8 T3_2 T4_8 v

private theorem ok_root_2_8_0 : run_root_2_8 T5_0 suffix2545 = some suffix2547 := by decide +kernel

private theorem ok_root_2_8_1 : run_root_2_8 T5_1 suffix2547 = some suffix2547 := by decide +kernel

private theorem ok_root_2_8_2 : run_root_2_8 T5_2 suffix2547 = some suffix2547 := by decide +kernel

private theorem ok_root_2_8_3 : run_root_2_8 T5_3 suffix2547 = some suffix2547 := by decide +kernel

private theorem ok_root_2_8_4 : run_root_2_8 T5_4 suffix2547 = some suffix2547 := by decide +kernel

private theorem ok_root_2_8_5 : run_root_2_8 T5_5 suffix2547 = some suffix2547 := by decide +kernel

private theorem ok_root_2_8_6 : run_root_2_8 T5_6 suffix2547 = some suffix2547 := by decide +kernel

private theorem ok_root_2_8_7 : run_root_2_8 T5_7 suffix2547 = some suffix2547 := by decide +kernel

private theorem ok_root_2_8_8 : run_root_2_8 T5_8 suffix2547 = some suffix2547 := by decide +kernel

private theorem ok_root_2_8_9 : run_root_2_8 T5_9 suffix2547 = some suffix2548 := by decide +kernel

private theorem ok_root_2_8_10 : run_root_2_8 T5_10 suffix2548 = some suffix2732 := by decide +kernel

private theorem ok_root_2_8_11_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_8.l.v).add T3_2.l.v).add T4_8.l.v).add T5_11.l.v) T1_11.l T2_8.l T3_2.l T4_8.l T5_11.l suffix2733 = some suffix2734 := by decide +kernel

private theorem ok_root_2_8_11_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_8.l.v).add T3_2.l.v).add T4_8.l.v).add T5_11.r.v) T1_11.l T2_8.l T3_2.l T4_8.l T5_11.r suffix2734 = some suffix2735 := by decide +kernel

private theorem ok_root_2_8_11_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_8.l.v).add T3_2.l.v).add T4_8.r.v).add T5_11.l.v) T1_11.l T2_8.l T3_2.l T4_8.r T5_11.l suffix2735 = some suffix2735 := by decide +kernel

private theorem ok_root_2_8_11_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_8.l.v).add T3_2.l.v).add T4_8.r.v).add T5_11.r.v) T1_11.l T2_8.l T3_2.l T4_8.r T5_11.r suffix2735 = some suffix2735 := by decide +kernel

private theorem ok_root_2_8_11_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_8.l.v).add T3_2.r.v).add T4_8.l.v).add T5_11.l.v) T1_11.l T2_8.l T3_2.r T4_8.l T5_11.l suffix2735 = some suffix2991 := by decide +kernel

private theorem ok_root_2_8_11_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_8.l.v).add T3_2.r.v).add T4_8.l.v).add T5_11.r.v) T1_11.l T2_8.l T3_2.r T4_8.l T5_11.r suffix2991 = some suffix3005 := by decide +kernel

private theorem ok_root_2_8_11_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_8.l.v).add T3_2.r.v).add T4_8.r.v).add T5_11.l.v) T1_11.l T2_8.l T3_2.r T4_8.r T5_11.l suffix3005 = some suffix3015 := by decide +kernel

private theorem ok_root_2_8_11_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_8.l.v).add T3_2.r.v).add T4_8.r.v).add T5_11.r.v) T1_11.l T2_8.l T3_2.r T4_8.r T5_11.r suffix3015 = some suffix3020 := by decide +kernel

private theorem ok_root_2_8_11_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_8.r.v).add T3_2.l.v).add T4_8.l.v).add T5_11.l.v) T1_11.l T2_8.r T3_2.l T4_8.l T5_11.l suffix3020 = some suffix3020 := by decide +kernel

private theorem ok_root_2_8_11_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_8.r.v).add T3_2.l.v).add T4_8.l.v).add T5_11.r.v) T1_11.l T2_8.r T3_2.l T4_8.l T5_11.r suffix3020 = some suffix3020 := by decide +kernel

private theorem ok_root_2_8_11_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_8.r.v).add T3_2.l.v).add T4_8.r.v).add T5_11.l.v) T1_11.l T2_8.r T3_2.l T4_8.r T5_11.l suffix3020 = some suffix3020 := by decide +kernel

private theorem ok_root_2_8_11_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_8.r.v).add T3_2.l.v).add T4_8.r.v).add T5_11.r.v) T1_11.l T2_8.r T3_2.l T4_8.r T5_11.r suffix3020 = some suffix3020 := by decide +kernel

private theorem ok_root_2_8_11_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_8.r.v).add T3_2.r.v).add T4_8.l.v).add T5_11.l.v) T1_11.l T2_8.r T3_2.r T4_8.l T5_11.l suffix3020 = some suffix3030 := by decide +kernel

private theorem ok_root_2_8_11_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_8.r.v).add T3_2.r.v).add T4_8.l.v).add T5_11.r.v) T1_11.l T2_8.r T3_2.r T4_8.l T5_11.r suffix3030 = some suffix3031 := by decide +kernel

private theorem ok_root_2_8_11_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_8.r.v).add T3_2.r.v).add T4_8.r.v).add T5_11.l.v) T1_11.l T2_8.r T3_2.r T4_8.r T5_11.l suffix3031 = some suffix3032 := by decide +kernel

private theorem ok_root_2_8_11_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_8.r.v).add T3_2.r.v).add T4_8.r.v).add T5_11.r.v) T1_11.l T2_8.r T3_2.r T4_8.r T5_11.r suffix3032 = some suffix3033 := by decide +kernel

private theorem ok_root_2_8_11_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_8.l.v).add T3_2.l.v).add T4_8.l.v).add T5_11.l.v) T1_11.r T2_8.l T3_2.l T4_8.l T5_11.l suffix3033 = some suffix3034 := by decide +kernel

private theorem ok_root_2_8_11_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_8.l.v).add T3_2.l.v).add T4_8.l.v).add T5_11.r.v) T1_11.r T2_8.l T3_2.l T4_8.l T5_11.r suffix3034 = some suffix3034 := by decide +kernel

private theorem ok_root_2_8_11_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_8.l.v).add T3_2.l.v).add T4_8.r.v).add T5_11.l.v) T1_11.r T2_8.l T3_2.l T4_8.r T5_11.l suffix3034 = some suffix3034 := by decide +kernel

private theorem ok_root_2_8_11_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_8.l.v).add T3_2.l.v).add T4_8.r.v).add T5_11.r.v) T1_11.r T2_8.l T3_2.l T4_8.r T5_11.r suffix3034 = some suffix3034 := by decide +kernel

private theorem ok_root_2_8_11_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_8.l.v).add T3_2.r.v).add T4_8.l.v).add T5_11.l.v) T1_11.r T2_8.l T3_2.r T4_8.l T5_11.l suffix3034 = some suffix3048 := by decide +kernel

private theorem ok_root_2_8_11_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_8.l.v).add T3_2.r.v).add T4_8.l.v).add T5_11.r.v) T1_11.r T2_8.l T3_2.r T4_8.l T5_11.r suffix3048 = some suffix3049 := by decide +kernel

private theorem ok_root_2_8_11_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_8.l.v).add T3_2.r.v).add T4_8.r.v).add T5_11.l.v) T1_11.r T2_8.l T3_2.r T4_8.r T5_11.l suffix3049 = some suffix3050 := by decide +kernel

private theorem ok_root_2_8_11_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_8.l.v).add T3_2.r.v).add T4_8.r.v).add T5_11.r.v) T1_11.r T2_8.l T3_2.r T4_8.r T5_11.r suffix3050 = some suffix3051 := by decide +kernel

private theorem ok_root_2_8_11_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_8.r.v).add T3_2.l.v).add T4_8.l.v).add T5_11.l.v) T1_11.r T2_8.r T3_2.l T4_8.l T5_11.l suffix3051 = some suffix3051 := by decide +kernel

private theorem ok_root_2_8_11_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_8.r.v).add T3_2.l.v).add T4_8.l.v).add T5_11.r.v) T1_11.r T2_8.r T3_2.l T4_8.l T5_11.r suffix3051 = some suffix3051 := by decide +kernel

private theorem ok_root_2_8_11_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_8.r.v).add T3_2.l.v).add T4_8.r.v).add T5_11.l.v) T1_11.r T2_8.r T3_2.l T4_8.r T5_11.l suffix3051 = some suffix3051 := by decide +kernel

private theorem ok_root_2_8_11_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_8.r.v).add T3_2.l.v).add T4_8.r.v).add T5_11.r.v) T1_11.r T2_8.r T3_2.l T4_8.r T5_11.r suffix3051 = some suffix3051 := by decide +kernel

private theorem ok_root_2_8_11_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_8.r.v).add T3_2.r.v).add T4_8.l.v).add T5_11.l.v) T1_11.r T2_8.r T3_2.r T4_8.l T5_11.l suffix3051 = some suffix3056 := by decide +kernel

private theorem ok_root_2_8_11_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_8.r.v).add T3_2.r.v).add T4_8.l.v).add T5_11.r.v) T1_11.r T2_8.r T3_2.r T4_8.l T5_11.r suffix3056 = some suffix3057 := by decide +kernel

private theorem ok_root_2_8_11_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_8.r.v).add T3_2.r.v).add T4_8.r.v).add T5_11.l.v) T1_11.r T2_8.r T3_2.r T4_8.r T5_11.l suffix3057 = some suffix3058 := by decide +kernel

private theorem ok_root_2_8_11_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_8.r.v).add T3_2.r.v).add T4_8.r.v).add T5_11.r.v) T1_11.r T2_8.r T3_2.r T4_8.r T5_11.r suffix3058 = some suffix3058 := by decide +kernel

private theorem ok_root_2_8_11 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_11.v).add T2_8.v).add T3_2.v).add T4_8.v).add T5_11.v) T1_11 T2_8 T3_2 T4_8 T5_11 suffix2732 = some suffix3058 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_11 T2_8 T3_2 T4_8 T5_11 suffix2733 = some suffix3058
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3033)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3020)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2735)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2735)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2734)
            · exact ok_root_2_8_11_b0
            · exact ok_root_2_8_11_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2735)
            · exact ok_root_2_8_11_b2
            · exact ok_root_2_8_11_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3005)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2991)
            · exact ok_root_2_8_11_b4
            · exact ok_root_2_8_11_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3015)
            · exact ok_root_2_8_11_b6
            · exact ok_root_2_8_11_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3020)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3020)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3020)
            · exact ok_root_2_8_11_b8
            · exact ok_root_2_8_11_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3020)
            · exact ok_root_2_8_11_b10
            · exact ok_root_2_8_11_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3031)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3030)
            · exact ok_root_2_8_11_b12
            · exact ok_root_2_8_11_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3032)
            · exact ok_root_2_8_11_b14
            · exact ok_root_2_8_11_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3051)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3034)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3034)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3034)
            · exact ok_root_2_8_11_b16
            · exact ok_root_2_8_11_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3034)
            · exact ok_root_2_8_11_b18
            · exact ok_root_2_8_11_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3049)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3048)
            · exact ok_root_2_8_11_b20
            · exact ok_root_2_8_11_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3050)
            · exact ok_root_2_8_11_b22
            · exact ok_root_2_8_11_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3051)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3051)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3051)
            · exact ok_root_2_8_11_b24
            · exact ok_root_2_8_11_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3051)
            · exact ok_root_2_8_11_b26
            · exact ok_root_2_8_11_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3057)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3056)
            · exact ok_root_2_8_11_b28
            · exact ok_root_2_8_11_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3058)
            · exact ok_root_2_8_11_b30
            · exact ok_root_2_8_11_b31

private theorem ok_root_2_8 : run_root_2 T4_8 suffix2545 = some suffix3058 := by
  have h12 : allH [] run_root_2_8 suffix3058 = some suffix3058 := rfl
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

private theorem ok_root_2_9 : run_root_2 T4_9 suffix3058 = some suffix3060 := by decide +kernel

private theorem ok_root_2_10 : run_root_2 T4_10 suffix3060 = some suffix3060 := by decide +kernel

private theorem ok_root_2_11 : run_root_2 T4_11 suffix3060 = some suffix3060 := by decide +kernel

private theorem ok_root_2 : run_root T3_2 suffix73 = some suffix3060 := by
  have h12 : allH [] run_root_2 suffix3060 = some suffix3060 := rfl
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
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_11.v).add T2_8.v).add T3_3.v).add v.v) T1_11 T2_8 T3_3 v L5

private theorem ok_root_3_0 : run_root_3 T4_0 suffix3060 = some suffix3060 := by decide +kernel

private theorem ok_root_3_1 : run_root_3 T4_1 suffix3060 = some suffix3062 := by decide +kernel

private theorem ok_root_3_2 : run_root_3 T4_2 suffix3062 = some suffix3062 := by decide +kernel

private theorem ok_root_3_3 : run_root_3 T4_3 suffix3062 = some suffix3062 := by decide +kernel

private theorem ok_root_3_4 : run_root_3 T4_4 suffix3062 = some suffix3062 := by decide +kernel

private theorem ok_root_3_5 : run_root_3 T4_5 suffix3062 = some suffix3062 := by decide +kernel

private theorem ok_root_3_6 : run_root_3 T4_6 suffix3062 = some suffix3066 := by decide +kernel

private noncomputable def run_root_3_7 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_11.v).add T2_8.v).add T3_3.v).add T4_7.v).add v.v) T1_11 T2_8 T3_3 T4_7 v

private theorem ok_root_3_7_0 : run_root_3_7 T5_0 suffix3066 = some suffix3067 := by decide +kernel

private theorem ok_root_3_7_1 : run_root_3_7 T5_1 suffix3067 = some suffix3067 := by decide +kernel

private theorem ok_root_3_7_2 : run_root_3_7 T5_2 suffix3067 = some suffix3067 := by decide +kernel

private theorem ok_root_3_7_3 : run_root_3_7 T5_3 suffix3067 = some suffix3067 := by decide +kernel

private theorem ok_root_3_7_4 : run_root_3_7 T5_4 suffix3067 = some suffix3067 := by decide +kernel

private theorem ok_root_3_7_5 : run_root_3_7 T5_5 suffix3067 = some suffix3067 := by decide +kernel

private theorem ok_root_3_7_6 : run_root_3_7 T5_6 suffix3067 = some suffix3067 := by decide +kernel

private theorem ok_root_3_7_7 : run_root_3_7 T5_7 suffix3067 = some suffix3068 := by decide +kernel

private theorem ok_root_3_7_8 : run_root_3_7 T5_8 suffix3068 = some suffix3069 := by decide +kernel

private theorem ok_root_3_7_9 : run_root_3_7 T5_9 suffix3069 = some suffix3073 := by decide +kernel

private theorem ok_root_3_7_10_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_8.l.v).add T3_3.l.v).add T4_7.l.v).add T5_10.l.v) T1_11.l T2_8.l T3_3.l T4_7.l T5_10.l suffix3074 = some suffix3085 := by decide +kernel

private theorem ok_root_3_7_10_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_8.l.v).add T3_3.l.v).add T4_7.l.v).add T5_10.r.v) T1_11.l T2_8.l T3_3.l T4_7.l T5_10.r suffix3085 = some suffix3112 := by decide +kernel

private theorem ok_root_3_7_10_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_8.l.v).add T3_3.l.v).add T4_7.r.v).add T5_10.l.v) T1_11.l T2_8.l T3_3.l T4_7.r T5_10.l suffix3112 = some suffix3147 := by decide +kernel

private theorem ok_root_3_7_10_b3_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.l.v).add T3_3.l.l.v).add T4_7.r.l.v).add T5_10.r.l.v) T1_11.l.l T2_8.l.l T3_3.l.l T4_7.r.l T5_10.r.l suffix3148 = some suffix3181 := by decide +kernel

private theorem ok_root_3_7_10_b3_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.l.v).add T3_3.l.l.v).add T4_7.r.l.v).add T5_10.r.r.v) T1_11.l.l T2_8.l.l T3_3.l.l T4_7.r.l T5_10.r.r suffix3181 = some suffix3214 := by decide +kernel

private theorem ok_root_3_7_10_b3_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.l.v).add T3_3.l.l.v).add T4_7.r.r.v).add T5_10.r.l.v) T1_11.l.l T2_8.l.l T3_3.l.l T4_7.r.r T5_10.r.l suffix3214 = some suffix3247 := by decide +kernel

private theorem ok_root_3_7_10_b3_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.l.v).add T3_3.l.l.v).add T4_7.r.r.v).add T5_10.r.r.v) T1_11.l.l T2_8.l.l T3_3.l.l T4_7.r.r T5_10.r.r suffix3247 = some suffix3280 := by decide +kernel

private theorem ok_root_3_7_10_b3_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.l.v).add T3_3.l.r.v).add T4_7.r.l.v).add T5_10.r.l.v) T1_11.l.l T2_8.l.l T3_3.l.r T4_7.r.l T5_10.r.l suffix3280 = some suffix3281 := by decide +kernel

private theorem ok_root_3_7_10_b3_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.l.v).add T3_3.l.r.v).add T4_7.r.l.v).add T5_10.r.r.v) T1_11.l.l T2_8.l.l T3_3.l.r T4_7.r.l T5_10.r.r suffix3281 = some suffix3282 := by decide +kernel

private theorem ok_root_3_7_10_b3_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.l.v).add T3_3.l.r.v).add T4_7.r.r.v).add T5_10.r.l.v) T1_11.l.l T2_8.l.l T3_3.l.r T4_7.r.r T5_10.r.l suffix3282 = some suffix3315 := by decide +kernel

private theorem ok_root_3_7_10_b3_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.l.v).add T3_3.l.r.v).add T4_7.r.r.v).add T5_10.r.r.v) T1_11.l.l T2_8.l.l T3_3.l.r T4_7.r.r T5_10.r.r suffix3315 = some suffix3348 := by decide +kernel

private theorem ok_root_3_7_10_b3_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.r.v).add T3_3.l.l.v).add T4_7.r.l.v).add T5_10.r.l.v) T1_11.l.l T2_8.l.r T3_3.l.l T4_7.r.l T5_10.r.l suffix3348 = some suffix3381 := by decide +kernel

private theorem ok_root_3_7_10_b3_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.r.v).add T3_3.l.l.v).add T4_7.r.l.v).add T5_10.r.r.v) T1_11.l.l T2_8.l.r T3_3.l.l T4_7.r.l T5_10.r.r suffix3381 = some suffix3414 := by decide +kernel

private theorem ok_root_3_7_10_b3_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.r.v).add T3_3.l.l.v).add T4_7.r.r.v).add T5_10.r.l.v) T1_11.l.l T2_8.l.r T3_3.l.l T4_7.r.r T5_10.r.l suffix3414 = some suffix3447 := by decide +kernel

private theorem ok_root_3_7_10_b3_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.r.v).add T3_3.l.l.v).add T4_7.r.r.v).add T5_10.r.r.v) T1_11.l.l T2_8.l.r T3_3.l.l T4_7.r.r T5_10.r.r suffix3447 = some suffix3480 := by decide +kernel

private theorem ok_root_3_7_10_b3_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.r.v).add T3_3.l.r.v).add T4_7.r.l.v).add T5_10.r.l.v) T1_11.l.l T2_8.l.r T3_3.l.r T4_7.r.l T5_10.r.l suffix3480 = some suffix3503 := by decide +kernel

private theorem ok_root_3_7_10_b3_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.r.v).add T3_3.l.r.v).add T4_7.r.l.v).add T5_10.r.r.v) T1_11.l.l T2_8.l.r T3_3.l.r T4_7.r.l T5_10.r.r suffix3503 = some suffix3504 := by decide +kernel

private theorem ok_root_3_7_10_b3_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.r.v).add T3_3.l.r.v).add T4_7.r.r.v).add T5_10.r.l.v) T1_11.l.l T2_8.l.r T3_3.l.r T4_7.r.r T5_10.r.l suffix3504 = some suffix3537 := by decide +kernel

private theorem ok_root_3_7_10_b3_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.r.v).add T3_3.l.r.v).add T4_7.r.r.v).add T5_10.r.r.v) T1_11.l.l T2_8.l.r T3_3.l.r T4_7.r.r T5_10.r.r suffix3537 = some suffix3570 := by decide +kernel

private theorem ok_root_3_7_10_b3_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.l.l.v).add T3_3.l.l.v).add T4_7.r.l.v).add T5_10.r.l.v) T1_11.l.r T2_8.l.l T3_3.l.l T4_7.r.l T5_10.r.l suffix3570 = some suffix3602 := by decide +kernel

private theorem ok_root_3_7_10_b3_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.l.l.v).add T3_3.l.l.v).add T4_7.r.l.v).add T5_10.r.r.v) T1_11.l.r T2_8.l.l T3_3.l.l T4_7.r.l T5_10.r.r suffix3602 = some suffix3635 := by decide +kernel

private theorem ok_root_3_7_10_b3_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.l.l.v).add T3_3.l.l.v).add T4_7.r.r.v).add T5_10.r.l.v) T1_11.l.r T2_8.l.l T3_3.l.l T4_7.r.r T5_10.r.l suffix3635 = some suffix3668 := by decide +kernel

private theorem ok_root_3_7_10_b3_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.l.l.v).add T3_3.l.l.v).add T4_7.r.r.v).add T5_10.r.r.v) T1_11.l.r T2_8.l.l T3_3.l.l T4_7.r.r T5_10.r.r suffix3668 = some suffix3701 := by decide +kernel

private theorem ok_root_3_7_10_b3_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.l.l.v).add T3_3.l.r.v).add T4_7.r.l.v).add T5_10.r.l.v) T1_11.l.r T2_8.l.l T3_3.l.r T4_7.r.l T5_10.r.l suffix3701 = some suffix3702 := by decide +kernel

private theorem ok_root_3_7_10_b3_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.l.l.v).add T3_3.l.r.v).add T4_7.r.l.v).add T5_10.r.r.v) T1_11.l.r T2_8.l.l T3_3.l.r T4_7.r.l T5_10.r.r suffix3702 = some suffix3703 := by decide +kernel

private theorem ok_root_3_7_10_b3_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.l.l.v).add T3_3.l.r.v).add T4_7.r.r.v).add T5_10.r.l.v) T1_11.l.r T2_8.l.l T3_3.l.r T4_7.r.r T5_10.r.l suffix3703 = some suffix3724 := by decide +kernel

private theorem ok_root_3_7_10_b3_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.l.l.v).add T3_3.l.r.v).add T4_7.r.r.v).add T5_10.r.r.v) T1_11.l.r T2_8.l.l T3_3.l.r T4_7.r.r T5_10.r.r suffix3724 = some suffix3755 := by decide +kernel

private theorem ok_root_3_7_10_b3_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.l.r.v).add T3_3.l.l.v).add T4_7.r.l.v).add T5_10.r.l.v) T1_11.l.r T2_8.l.r T3_3.l.l T4_7.r.l T5_10.r.l suffix3755 = some suffix3788 := by decide +kernel

private theorem ok_root_3_7_10_b3_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.l.r.v).add T3_3.l.l.v).add T4_7.r.l.v).add T5_10.r.r.v) T1_11.l.r T2_8.l.r T3_3.l.l T4_7.r.l T5_10.r.r suffix3788 = some suffix3821 := by decide +kernel

private theorem ok_root_3_7_10_b3_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.l.r.v).add T3_3.l.l.v).add T4_7.r.r.v).add T5_10.r.l.v) T1_11.l.r T2_8.l.r T3_3.l.l T4_7.r.r T5_10.r.l suffix3821 = some suffix3854 := by decide +kernel

private theorem ok_root_3_7_10_b3_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.l.r.v).add T3_3.l.l.v).add T4_7.r.r.v).add T5_10.r.r.v) T1_11.l.r T2_8.l.r T3_3.l.l T4_7.r.r T5_10.r.r suffix3854 = some suffix3887 := by decide +kernel

private theorem ok_root_3_7_10_b3_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.l.r.v).add T3_3.l.r.v).add T4_7.r.l.v).add T5_10.r.l.v) T1_11.l.r T2_8.l.r T3_3.l.r T4_7.r.l T5_10.r.l suffix3887 = some suffix3908 := by decide +kernel

private theorem ok_root_3_7_10_b3_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.l.r.v).add T3_3.l.r.v).add T4_7.r.l.v).add T5_10.r.r.v) T1_11.l.r T2_8.l.r T3_3.l.r T4_7.r.l T5_10.r.r suffix3908 = some suffix3931 := by decide +kernel

private theorem ok_root_3_7_10_b3_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.l.r.v).add T3_3.l.r.v).add T4_7.r.r.v).add T5_10.r.l.v) T1_11.l.r T2_8.l.r T3_3.l.r T4_7.r.r T5_10.r.l suffix3931 = some suffix3962 := by decide +kernel

private theorem ok_root_3_7_10_b3_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.l.r.v).add T3_3.l.r.v).add T4_7.r.r.v).add T5_10.r.r.v) T1_11.l.r T2_8.l.r T3_3.l.r T4_7.r.r T5_10.r.r suffix3962 = some suffix3995 := by decide +kernel

private theorem ok_root_3_7_10_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_8.l.v).add T3_3.l.v).add T4_7.r.v).add T5_10.r.v) T1_11.l T2_8.l T3_3.l T4_7.r T5_10.r suffix3147 = some suffix3995 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_11.l T2_8.l T3_3.l T4_7.r T5_10.r suffix3148 = some suffix3995
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3570)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3348)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3280)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3214)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3181)
            · exact ok_root_3_7_10_b3_b0
            · exact ok_root_3_7_10_b3_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3247)
            · exact ok_root_3_7_10_b3_b2
            · exact ok_root_3_7_10_b3_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3282)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3281)
            · exact ok_root_3_7_10_b3_b4
            · exact ok_root_3_7_10_b3_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3315)
            · exact ok_root_3_7_10_b3_b6
            · exact ok_root_3_7_10_b3_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3480)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3414)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3381)
            · exact ok_root_3_7_10_b3_b8
            · exact ok_root_3_7_10_b3_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3447)
            · exact ok_root_3_7_10_b3_b10
            · exact ok_root_3_7_10_b3_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3504)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3503)
            · exact ok_root_3_7_10_b3_b12
            · exact ok_root_3_7_10_b3_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3537)
            · exact ok_root_3_7_10_b3_b14
            · exact ok_root_3_7_10_b3_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3755)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3701)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3635)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3602)
            · exact ok_root_3_7_10_b3_b16
            · exact ok_root_3_7_10_b3_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3668)
            · exact ok_root_3_7_10_b3_b18
            · exact ok_root_3_7_10_b3_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3703)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3702)
            · exact ok_root_3_7_10_b3_b20
            · exact ok_root_3_7_10_b3_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3724)
            · exact ok_root_3_7_10_b3_b22
            · exact ok_root_3_7_10_b3_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3887)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3821)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3788)
            · exact ok_root_3_7_10_b3_b24
            · exact ok_root_3_7_10_b3_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3854)
            · exact ok_root_3_7_10_b3_b26
            · exact ok_root_3_7_10_b3_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3931)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3908)
            · exact ok_root_3_7_10_b3_b28
            · exact ok_root_3_7_10_b3_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3962)
            · exact ok_root_3_7_10_b3_b30
            · exact ok_root_3_7_10_b3_b31

private theorem ok_root_3_7_10_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_8.l.v).add T3_3.r.v).add T4_7.l.v).add T5_10.l.v) T1_11.l T2_8.l T3_3.r T4_7.l T5_10.l suffix3995 = some suffix3996 := by decide +kernel

private theorem ok_root_3_7_10_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_8.l.v).add T3_3.r.v).add T4_7.l.v).add T5_10.r.v) T1_11.l T2_8.l T3_3.r T4_7.l T5_10.r suffix3996 = some suffix3997 := by decide +kernel

private theorem ok_root_3_7_10_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_8.l.v).add T3_3.r.v).add T4_7.r.v).add T5_10.l.v) T1_11.l T2_8.l T3_3.r T4_7.r T5_10.l suffix3997 = some suffix4001 := by decide +kernel

private theorem ok_root_3_7_10_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_8.l.v).add T3_3.r.v).add T4_7.r.v).add T5_10.r.v) T1_11.l T2_8.l T3_3.r T4_7.r T5_10.r suffix4001 = some suffix4070 := by decide +kernel

private theorem ok_root_3_7_10_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_8.r.v).add T3_3.l.v).add T4_7.l.v).add T5_10.l.v) T1_11.l T2_8.r T3_3.l T4_7.l T5_10.l suffix4070 = some suffix4073 := by decide +kernel

private theorem ok_root_3_7_10_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_8.r.v).add T3_3.l.v).add T4_7.l.v).add T5_10.r.v) T1_11.l T2_8.r T3_3.l T4_7.l T5_10.r suffix4073 = some suffix4079 := by decide +kernel

private theorem ok_root_3_7_10_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_8.r.v).add T3_3.l.v).add T4_7.r.v).add T5_10.l.v) T1_11.l T2_8.r T3_3.l T4_7.r T5_10.l suffix4079 = some suffix4088 := by decide +kernel

private theorem ok_root_3_7_10_b11_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.r.l.v).add T3_3.l.l.v).add T4_7.r.l.v).add T5_10.r.l.v) T1_11.l.l T2_8.r.l T3_3.l.l T4_7.r.l T5_10.r.l suffix4089 = some suffix4103 := by decide +kernel

private theorem ok_root_3_7_10_b11_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.r.l.v).add T3_3.l.l.v).add T4_7.r.l.v).add T5_10.r.r.v) T1_11.l.l T2_8.r.l T3_3.l.l T4_7.r.l T5_10.r.r suffix4103 = some suffix4122 := by decide +kernel

private theorem ok_root_3_7_10_b11_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.r.l.v).add T3_3.l.l.v).add T4_7.r.r.v).add T5_10.r.l.v) T1_11.l.l T2_8.r.l T3_3.l.l T4_7.r.r T5_10.r.l suffix4122 = some suffix4145 := by decide +kernel

private theorem ok_root_3_7_10_b11_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.r.l.v).add T3_3.l.l.v).add T4_7.r.r.v).add T5_10.r.r.v) T1_11.l.l T2_8.r.l T3_3.l.l T4_7.r.r T5_10.r.r suffix4145 = some suffix4178 := by decide +kernel

private theorem ok_root_3_7_10_b11_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.r.l.v).add T3_3.l.r.v).add T4_7.r.l.v).add T5_10.r.l.v) T1_11.l.l T2_8.r.l T3_3.l.r T4_7.r.l T5_10.r.l suffix4178 = some suffix4183 := by decide +kernel

private theorem ok_root_3_7_10_b11_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.r.l.v).add T3_3.l.r.v).add T4_7.r.l.v).add T5_10.r.r.v) T1_11.l.l T2_8.r.l T3_3.l.r T4_7.r.l T5_10.r.r suffix4183 = some suffix4184 := by decide +kernel

private theorem ok_root_3_7_10_b11_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.r.l.v).add T3_3.l.r.v).add T4_7.r.r.v).add T5_10.r.l.v) T1_11.l.l T2_8.r.l T3_3.l.r T4_7.r.r T5_10.r.l suffix4184 = some suffix4206 := by decide +kernel

private theorem ok_root_3_7_10_b11_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.r.l.v).add T3_3.l.r.v).add T4_7.r.r.v).add T5_10.r.r.v) T1_11.l.l T2_8.r.l T3_3.l.r T4_7.r.r T5_10.r.r suffix4206 = some suffix4237 := by decide +kernel

private theorem ok_root_3_7_10_b11_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.r.r.v).add T3_3.l.l.v).add T4_7.r.l.v).add T5_10.r.l.v) T1_11.l.l T2_8.r.r T3_3.l.l T4_7.r.l T5_10.r.l suffix4237 = some suffix4237 := by decide +kernel

private theorem ok_root_3_7_10_b11_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.r.r.v).add T3_3.l.l.v).add T4_7.r.l.v).add T5_10.r.r.v) T1_11.l.l T2_8.r.r T3_3.l.l T4_7.r.l T5_10.r.r suffix4237 = some suffix4238 := by decide +kernel

private theorem ok_root_3_7_10_b11_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.r.r.v).add T3_3.l.l.v).add T4_7.r.r.v).add T5_10.r.l.v) T1_11.l.l T2_8.r.r T3_3.l.l T4_7.r.r T5_10.r.l suffix4238 = some suffix4239 := by decide +kernel

private theorem ok_root_3_7_10_b11_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.r.r.v).add T3_3.l.l.v).add T4_7.r.r.v).add T5_10.r.r.v) T1_11.l.l T2_8.r.r T3_3.l.l T4_7.r.r T5_10.r.r suffix4239 = some suffix4240 := by decide +kernel

private theorem ok_root_3_7_10_b11_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.r.r.v).add T3_3.l.r.v).add T4_7.r.l.v).add T5_10.r.l.v) T1_11.l.l T2_8.r.r T3_3.l.r T4_7.r.l T5_10.r.l suffix4240 = some suffix4240 := by decide +kernel

private theorem ok_root_3_7_10_b11_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.r.r.v).add T3_3.l.r.v).add T4_7.r.l.v).add T5_10.r.r.v) T1_11.l.l T2_8.r.r T3_3.l.r T4_7.r.l T5_10.r.r suffix4240 = some suffix4240 := by decide +kernel

private theorem ok_root_3_7_10_b11_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.r.r.v).add T3_3.l.r.v).add T4_7.r.r.v).add T5_10.r.l.v) T1_11.l.l T2_8.r.r T3_3.l.r T4_7.r.r T5_10.r.l suffix4240 = some suffix4241 := by decide +kernel

private theorem ok_root_3_7_10_b11_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.r.r.v).add T3_3.l.r.v).add T4_7.r.r.v).add T5_10.r.r.v) T1_11.l.l T2_8.r.r T3_3.l.r T4_7.r.r T5_10.r.r suffix4241 = some suffix4242 := by decide +kernel

private theorem ok_root_3_7_10_b11_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.r.l.v).add T3_3.l.l.v).add T4_7.r.l.v).add T5_10.r.l.v) T1_11.l.r T2_8.r.l T3_3.l.l T4_7.r.l T5_10.r.l suffix4242 = some suffix4261 := by decide +kernel

private theorem ok_root_3_7_10_b11_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.r.l.v).add T3_3.l.l.v).add T4_7.r.l.v).add T5_10.r.r.v) T1_11.l.r T2_8.r.l T3_3.l.l T4_7.r.l T5_10.r.r suffix4261 = some suffix4281 := by decide +kernel

private theorem ok_root_3_7_10_b11_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.r.l.v).add T3_3.l.l.v).add T4_7.r.r.v).add T5_10.r.l.v) T1_11.l.r T2_8.r.l T3_3.l.l T4_7.r.r T5_10.r.l suffix4281 = some suffix4308 := by decide +kernel

private theorem ok_root_3_7_10_b11_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.r.l.v).add T3_3.l.l.v).add T4_7.r.r.v).add T5_10.r.r.v) T1_11.l.r T2_8.r.l T3_3.l.l T4_7.r.r T5_10.r.r suffix4308 = some suffix4341 := by decide +kernel

private theorem ok_root_3_7_10_b11_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.r.l.v).add T3_3.l.r.v).add T4_7.r.l.v).add T5_10.r.l.v) T1_11.l.r T2_8.r.l T3_3.l.r T4_7.r.l T5_10.r.l suffix4341 = some suffix4350 := by decide +kernel

private theorem ok_root_3_7_10_b11_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.r.l.v).add T3_3.l.r.v).add T4_7.r.l.v).add T5_10.r.r.v) T1_11.l.r T2_8.r.l T3_3.l.r T4_7.r.l T5_10.r.r suffix4350 = some suffix4362 := by decide +kernel

private theorem ok_root_3_7_10_b11_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.r.l.v).add T3_3.l.r.v).add T4_7.r.r.v).add T5_10.r.l.v) T1_11.l.r T2_8.r.l T3_3.l.r T4_7.r.r T5_10.r.l suffix4362 = some suffix4392 := by decide +kernel

private theorem ok_root_3_7_10_b11_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.r.l.v).add T3_3.l.r.v).add T4_7.r.r.v).add T5_10.r.r.v) T1_11.l.r T2_8.r.l T3_3.l.r T4_7.r.r T5_10.r.r suffix4392 = some suffix4425 := by decide +kernel

private theorem ok_root_3_7_10_b11_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.r.r.v).add T3_3.l.l.v).add T4_7.r.l.v).add T5_10.r.l.v) T1_11.l.r T2_8.r.r T3_3.l.l T4_7.r.l T5_10.r.l suffix4425 = some suffix4426 := by decide +kernel

private theorem ok_root_3_7_10_b11_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.r.r.v).add T3_3.l.l.v).add T4_7.r.l.v).add T5_10.r.r.v) T1_11.l.r T2_8.r.r T3_3.l.l T4_7.r.l T5_10.r.r suffix4426 = some suffix4427 := by decide +kernel

private theorem ok_root_3_7_10_b11_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.r.r.v).add T3_3.l.l.v).add T4_7.r.r.v).add T5_10.r.l.v) T1_11.l.r T2_8.r.r T3_3.l.l T4_7.r.r T5_10.r.l suffix4427 = some suffix4428 := by decide +kernel

private theorem ok_root_3_7_10_b11_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.r.r.v).add T3_3.l.l.v).add T4_7.r.r.v).add T5_10.r.r.v) T1_11.l.r T2_8.r.r T3_3.l.l T4_7.r.r T5_10.r.r suffix4428 = some suffix4435 := by decide +kernel

private theorem ok_root_3_7_10_b11_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.r.r.v).add T3_3.l.r.v).add T4_7.r.l.v).add T5_10.r.l.v) T1_11.l.r T2_8.r.r T3_3.l.r T4_7.r.l T5_10.r.l suffix4435 = some suffix4436 := by decide +kernel

private theorem ok_root_3_7_10_b11_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.r.r.v).add T3_3.l.r.v).add T4_7.r.l.v).add T5_10.r.r.v) T1_11.l.r T2_8.r.r T3_3.l.r T4_7.r.l T5_10.r.r suffix4436 = some suffix4437 := by decide +kernel

private theorem ok_root_3_7_10_b11_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.r.r.v).add T3_3.l.r.v).add T4_7.r.r.v).add T5_10.r.l.v) T1_11.l.r T2_8.r.r T3_3.l.r T4_7.r.r T5_10.r.l suffix4437 = some suffix4438 := by decide +kernel

private theorem ok_root_3_7_10_b11_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.r.r.v).add T3_3.l.r.v).add T4_7.r.r.v).add T5_10.r.r.v) T1_11.l.r T2_8.r.r T3_3.l.r T4_7.r.r T5_10.r.r suffix4438 = some suffix4449 := by decide +kernel

private theorem ok_root_3_7_10_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_8.r.v).add T3_3.l.v).add T4_7.r.v).add T5_10.r.v) T1_11.l T2_8.r T3_3.l T4_7.r T5_10.r suffix4088 = some suffix4449 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_11.l T2_8.r T3_3.l T4_7.r T5_10.r suffix4089 = some suffix4449
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4242)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4237)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4178)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4122)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4103)
            · exact ok_root_3_7_10_b11_b0
            · exact ok_root_3_7_10_b11_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4145)
            · exact ok_root_3_7_10_b11_b2
            · exact ok_root_3_7_10_b11_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4184)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4183)
            · exact ok_root_3_7_10_b11_b4
            · exact ok_root_3_7_10_b11_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4206)
            · exact ok_root_3_7_10_b11_b6
            · exact ok_root_3_7_10_b11_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4240)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4238)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4237)
            · exact ok_root_3_7_10_b11_b8
            · exact ok_root_3_7_10_b11_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4239)
            · exact ok_root_3_7_10_b11_b10
            · exact ok_root_3_7_10_b11_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4240)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4240)
            · exact ok_root_3_7_10_b11_b12
            · exact ok_root_3_7_10_b11_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4241)
            · exact ok_root_3_7_10_b11_b14
            · exact ok_root_3_7_10_b11_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4425)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4341)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4281)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4261)
            · exact ok_root_3_7_10_b11_b16
            · exact ok_root_3_7_10_b11_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4308)
            · exact ok_root_3_7_10_b11_b18
            · exact ok_root_3_7_10_b11_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4362)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4350)
            · exact ok_root_3_7_10_b11_b20
            · exact ok_root_3_7_10_b11_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4392)
            · exact ok_root_3_7_10_b11_b22
            · exact ok_root_3_7_10_b11_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4435)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4427)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4426)
            · exact ok_root_3_7_10_b11_b24
            · exact ok_root_3_7_10_b11_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4428)
            · exact ok_root_3_7_10_b11_b26
            · exact ok_root_3_7_10_b11_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4437)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4436)
            · exact ok_root_3_7_10_b11_b28
            · exact ok_root_3_7_10_b11_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4438)
            · exact ok_root_3_7_10_b11_b30
            · exact ok_root_3_7_10_b11_b31

private theorem ok_root_3_7_10_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_8.r.v).add T3_3.r.v).add T4_7.l.v).add T5_10.l.v) T1_11.l T2_8.r T3_3.r T4_7.l T5_10.l suffix4449 = some suffix4450 := by decide +kernel

private theorem ok_root_3_7_10_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_8.r.v).add T3_3.r.v).add T4_7.l.v).add T5_10.r.v) T1_11.l T2_8.r T3_3.r T4_7.l T5_10.r suffix4450 = some suffix4451 := by decide +kernel

private theorem ok_root_3_7_10_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_8.r.v).add T3_3.r.v).add T4_7.r.v).add T5_10.l.v) T1_11.l T2_8.r T3_3.r T4_7.r T5_10.l suffix4451 = some suffix4454 := by decide +kernel

private theorem ok_root_3_7_10_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_8.r.v).add T3_3.r.v).add T4_7.r.v).add T5_10.r.v) T1_11.l T2_8.r T3_3.r T4_7.r T5_10.r suffix4454 = some suffix4519 := by decide +kernel

private theorem ok_root_3_7_10_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_8.l.v).add T3_3.l.v).add T4_7.l.v).add T5_10.l.v) T1_11.r T2_8.l T3_3.l T4_7.l T5_10.l suffix4519 = some suffix4521 := by decide +kernel

private theorem ok_root_3_7_10_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_8.l.v).add T3_3.l.v).add T4_7.l.v).add T5_10.r.v) T1_11.r T2_8.l T3_3.l T4_7.l T5_10.r suffix4521 = some suffix4526 := by decide +kernel

private theorem ok_root_3_7_10_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_8.l.v).add T3_3.l.v).add T4_7.r.v).add T5_10.l.v) T1_11.r T2_8.l T3_3.l T4_7.r T5_10.l suffix4526 = some suffix4533 := by decide +kernel

private theorem ok_root_3_7_10_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_8.l.v).add T3_3.l.v).add T4_7.r.v).add T5_10.r.v) T1_11.r T2_8.l T3_3.l T4_7.r T5_10.r suffix4533 = some suffix4742 := by decide +kernel

private theorem ok_root_3_7_10_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_8.l.v).add T3_3.r.v).add T4_7.l.v).add T5_10.l.v) T1_11.r T2_8.l T3_3.r T4_7.l T5_10.l suffix4742 = some suffix4742 := by decide +kernel

private theorem ok_root_3_7_10_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_8.l.v).add T3_3.r.v).add T4_7.l.v).add T5_10.r.v) T1_11.r T2_8.l T3_3.r T4_7.l T5_10.r suffix4742 = some suffix4742 := by decide +kernel

private theorem ok_root_3_7_10_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_8.l.v).add T3_3.r.v).add T4_7.r.v).add T5_10.l.v) T1_11.r T2_8.l T3_3.r T4_7.r T5_10.l suffix4742 = some suffix4743 := by decide +kernel

private theorem ok_root_3_7_10_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_8.l.v).add T3_3.r.v).add T4_7.r.v).add T5_10.r.v) T1_11.r T2_8.l T3_3.r T4_7.r T5_10.r suffix4743 = some suffix4748 := by decide +kernel

private theorem ok_root_3_7_10_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_8.r.v).add T3_3.l.v).add T4_7.l.v).add T5_10.l.v) T1_11.r T2_8.r T3_3.l T4_7.l T5_10.l suffix4748 = some suffix4749 := by decide +kernel

private theorem ok_root_3_7_10_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_8.r.v).add T3_3.l.v).add T4_7.l.v).add T5_10.r.v) T1_11.r T2_8.r T3_3.l T4_7.l T5_10.r suffix4749 = some suffix4752 := by decide +kernel

private theorem ok_root_3_7_10_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_8.r.v).add T3_3.l.v).add T4_7.r.v).add T5_10.l.v) T1_11.r T2_8.r T3_3.l T4_7.r T5_10.l suffix4752 = some suffix4757 := by decide +kernel

private theorem ok_root_3_7_10_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_8.r.v).add T3_3.l.v).add T4_7.r.v).add T5_10.r.v) T1_11.r T2_8.r T3_3.l T4_7.r T5_10.r suffix4757 = some suffix4875 := by decide +kernel

private theorem ok_root_3_7_10_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_8.r.v).add T3_3.r.v).add T4_7.l.v).add T5_10.l.v) T1_11.r T2_8.r T3_3.r T4_7.l T5_10.l suffix4875 = some suffix4876 := by decide +kernel

private theorem ok_root_3_7_10_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_8.r.v).add T3_3.r.v).add T4_7.l.v).add T5_10.r.v) T1_11.r T2_8.r T3_3.r T4_7.l T5_10.r suffix4876 = some suffix4877 := by decide +kernel

private theorem ok_root_3_7_10_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_8.r.v).add T3_3.r.v).add T4_7.r.v).add T5_10.l.v) T1_11.r T2_8.r T3_3.r T4_7.r T5_10.l suffix4877 = some suffix4878 := by decide +kernel

private theorem ok_root_3_7_10_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_8.r.v).add T3_3.r.v).add T4_7.r.v).add T5_10.r.v) T1_11.r T2_8.r T3_3.r T4_7.r T5_10.r suffix4878 = some suffix4899 := by decide +kernel

private theorem ok_root_3_7_10 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_11.v).add T2_8.v).add T3_3.v).add T4_7.v).add T5_10.v) T1_11 T2_8 T3_3 T4_7 T5_10 suffix3073 = some suffix4899 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_11 T2_8 T3_3 T4_7 T5_10 suffix3074 = some suffix4899
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4519)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4070)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3995)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3112)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3085)
            · exact ok_root_3_7_10_b0
            · exact ok_root_3_7_10_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3147)
            · exact ok_root_3_7_10_b2
            · exact ok_root_3_7_10_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3997)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3996)
            · exact ok_root_3_7_10_b4
            · exact ok_root_3_7_10_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4001)
            · exact ok_root_3_7_10_b6
            · exact ok_root_3_7_10_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4449)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4079)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4073)
            · exact ok_root_3_7_10_b8
            · exact ok_root_3_7_10_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4088)
            · exact ok_root_3_7_10_b10
            · exact ok_root_3_7_10_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4451)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4450)
            · exact ok_root_3_7_10_b12
            · exact ok_root_3_7_10_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4454)
            · exact ok_root_3_7_10_b14
            · exact ok_root_3_7_10_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4748)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4742)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4526)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4521)
            · exact ok_root_3_7_10_b16
            · exact ok_root_3_7_10_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4533)
            · exact ok_root_3_7_10_b18
            · exact ok_root_3_7_10_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4742)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4742)
            · exact ok_root_3_7_10_b20
            · exact ok_root_3_7_10_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4743)
            · exact ok_root_3_7_10_b22
            · exact ok_root_3_7_10_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4875)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4752)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4749)
            · exact ok_root_3_7_10_b24
            · exact ok_root_3_7_10_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4757)
            · exact ok_root_3_7_10_b26
            · exact ok_root_3_7_10_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4877)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4876)
            · exact ok_root_3_7_10_b28
            · exact ok_root_3_7_10_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4878)
            · exact ok_root_3_7_10_b30
            · exact ok_root_3_7_10_b31

private theorem ok_root_3_7_11_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_8.l.v).add T3_3.l.v).add T4_7.l.v).add T5_11.l.v) T1_11.l T2_8.l T3_3.l T4_7.l T5_11.l suffix4900 = some suffix4901 := by decide +kernel

private theorem ok_root_3_7_11_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_8.l.v).add T3_3.l.v).add T4_7.l.v).add T5_11.r.v) T1_11.l T2_8.l T3_3.l T4_7.l T5_11.r suffix4901 = some suffix4901 := by decide +kernel

private theorem ok_root_3_7_11_b2_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.l.v).add T3_3.l.l.v).add T4_7.r.l.v).add T5_11.l.l.v) T1_11.l.l T2_8.l.l T3_3.l.l T4_7.r.l T5_11.l.l suffix4902 = some suffix4903 := by decide +kernel

private theorem ok_root_3_7_11_b2_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.l.v).add T3_3.l.l.v).add T4_7.r.l.v).add T5_11.l.r.v) T1_11.l.l T2_8.l.l T3_3.l.l T4_7.r.l T5_11.l.r suffix4903 = some suffix4904 := by decide +kernel

private theorem ok_root_3_7_11_b2_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.l.v).add T3_3.l.l.v).add T4_7.r.r.v).add T5_11.l.l.v) T1_11.l.l T2_8.l.l T3_3.l.l T4_7.r.r T5_11.l.l suffix4904 = some suffix4937 := by decide +kernel

private theorem ok_root_3_7_11_b2_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.l.v).add T3_3.l.l.v).add T4_7.r.r.v).add T5_11.l.r.v) T1_11.l.l T2_8.l.l T3_3.l.l T4_7.r.r T5_11.l.r suffix4937 = some suffix4970 := by decide +kernel

private theorem ok_root_3_7_11_b2_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.l.v).add T3_3.l.r.v).add T4_7.r.l.v).add T5_11.l.l.v) T1_11.l.l T2_8.l.l T3_3.l.r T4_7.r.l T5_11.l.l suffix4970 = some suffix4971 := by decide +kernel

private theorem ok_root_3_7_11_b2_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.l.v).add T3_3.l.r.v).add T4_7.r.l.v).add T5_11.l.r.v) T1_11.l.l T2_8.l.l T3_3.l.r T4_7.r.l T5_11.l.r suffix4971 = some suffix4972 := by decide +kernel

private theorem ok_root_3_7_11_b2_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.l.v).add T3_3.l.r.v).add T4_7.r.r.v).add T5_11.l.l.v) T1_11.l.l T2_8.l.l T3_3.l.r T4_7.r.r T5_11.l.l suffix4972 = some suffix5005 := by decide +kernel

private theorem ok_root_3_7_11_b2_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.l.v).add T3_3.l.r.v).add T4_7.r.r.v).add T5_11.l.r.v) T1_11.l.l T2_8.l.l T3_3.l.r T4_7.r.r T5_11.l.r suffix5005 = some suffix5006 := by decide +kernel

private theorem ok_root_3_7_11_b2_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.r.v).add T3_3.l.l.v).add T4_7.r.l.v).add T5_11.l.l.v) T1_11.l.l T2_8.l.r T3_3.l.l T4_7.r.l T5_11.l.l suffix5006 = some suffix5007 := by decide +kernel

private theorem ok_root_3_7_11_b2_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.r.v).add T3_3.l.l.v).add T4_7.r.l.v).add T5_11.l.r.v) T1_11.l.l T2_8.l.r T3_3.l.l T4_7.r.l T5_11.l.r suffix5007 = some suffix5008 := by decide +kernel

private theorem ok_root_3_7_11_b2_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.r.v).add T3_3.l.l.v).add T4_7.r.r.v).add T5_11.l.l.v) T1_11.l.l T2_8.l.r T3_3.l.l T4_7.r.r T5_11.l.l suffix5008 = some suffix5041 := by decide +kernel

private theorem ok_root_3_7_11_b2_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.r.v).add T3_3.l.l.v).add T4_7.r.r.v).add T5_11.l.r.v) T1_11.l.l T2_8.l.r T3_3.l.l T4_7.r.r T5_11.l.r suffix5041 = some suffix5042 := by decide +kernel

private theorem ok_root_3_7_11_b2_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.r.v).add T3_3.l.r.v).add T4_7.r.l.v).add T5_11.l.l.v) T1_11.l.l T2_8.l.r T3_3.l.r T4_7.r.l T5_11.l.l suffix5042 = some suffix5043 := by decide +kernel

private theorem ok_root_3_7_11_b2_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.r.v).add T3_3.l.r.v).add T4_7.r.l.v).add T5_11.l.r.v) T1_11.l.l T2_8.l.r T3_3.l.r T4_7.r.l T5_11.l.r suffix5043 = some suffix5044 := by decide +kernel

private theorem ok_root_3_7_11_b2_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.r.v).add T3_3.l.r.v).add T4_7.r.r.v).add T5_11.l.l.v) T1_11.l.l T2_8.l.r T3_3.l.r T4_7.r.r T5_11.l.l suffix5044 = some suffix5077 := by decide +kernel

private theorem ok_root_3_7_11_b2_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.r.v).add T3_3.l.r.v).add T4_7.r.r.v).add T5_11.l.r.v) T1_11.l.l T2_8.l.r T3_3.l.r T4_7.r.r T5_11.l.r suffix5077 = some suffix5078 := by decide +kernel

private theorem ok_root_3_7_11_b2_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.l.l.v).add T3_3.l.l.v).add T4_7.r.l.v).add T5_11.l.l.v) T1_11.l.r T2_8.l.l T3_3.l.l T4_7.r.l T5_11.l.l suffix5078 = some suffix5079 := by decide +kernel

private theorem ok_root_3_7_11_b2_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.l.l.v).add T3_3.l.l.v).add T4_7.r.l.v).add T5_11.l.r.v) T1_11.l.r T2_8.l.l T3_3.l.l T4_7.r.l T5_11.l.r suffix5079 = some suffix5080 := by decide +kernel

private theorem ok_root_3_7_11_b2_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.l.l.v).add T3_3.l.l.v).add T4_7.r.r.v).add T5_11.l.l.v) T1_11.l.r T2_8.l.l T3_3.l.l T4_7.r.r T5_11.l.l suffix5080 = some suffix5113 := by decide +kernel

private theorem ok_root_3_7_11_b2_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.l.l.v).add T3_3.l.l.v).add T4_7.r.r.v).add T5_11.l.r.v) T1_11.l.r T2_8.l.l T3_3.l.l T4_7.r.r T5_11.l.r suffix5113 = some suffix5114 := by decide +kernel

private theorem ok_root_3_7_11_b2_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.l.l.v).add T3_3.l.r.v).add T4_7.r.l.v).add T5_11.l.l.v) T1_11.l.r T2_8.l.l T3_3.l.r T4_7.r.l T5_11.l.l suffix5114 = some suffix5115 := by decide +kernel

private theorem ok_root_3_7_11_b2_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.l.l.v).add T3_3.l.r.v).add T4_7.r.l.v).add T5_11.l.r.v) T1_11.l.r T2_8.l.l T3_3.l.r T4_7.r.l T5_11.l.r suffix5115 = some suffix5115 := by decide +kernel

private theorem ok_root_3_7_11_b2_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.l.l.v).add T3_3.l.r.v).add T4_7.r.r.v).add T5_11.l.l.v) T1_11.l.r T2_8.l.l T3_3.l.r T4_7.r.r T5_11.l.l suffix5115 = some suffix5146 := by decide +kernel

private theorem ok_root_3_7_11_b2_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.l.l.v).add T3_3.l.r.v).add T4_7.r.r.v).add T5_11.l.r.v) T1_11.l.r T2_8.l.l T3_3.l.r T4_7.r.r T5_11.l.r suffix5146 = some suffix5147 := by decide +kernel

private theorem ok_root_3_7_11_b2_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.l.r.v).add T3_3.l.l.v).add T4_7.r.l.v).add T5_11.l.l.v) T1_11.l.r T2_8.l.r T3_3.l.l T4_7.r.l T5_11.l.l suffix5147 = some suffix5148 := by decide +kernel

private theorem ok_root_3_7_11_b2_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.l.r.v).add T3_3.l.l.v).add T4_7.r.l.v).add T5_11.l.r.v) T1_11.l.r T2_8.l.r T3_3.l.l T4_7.r.l T5_11.l.r suffix5148 = some suffix5149 := by decide +kernel

private theorem ok_root_3_7_11_b2_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.l.r.v).add T3_3.l.l.v).add T4_7.r.r.v).add T5_11.l.l.v) T1_11.l.r T2_8.l.r T3_3.l.l T4_7.r.r T5_11.l.l suffix5149 = some suffix5182 := by decide +kernel

private theorem ok_root_3_7_11_b2_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.l.r.v).add T3_3.l.l.v).add T4_7.r.r.v).add T5_11.l.r.v) T1_11.l.r T2_8.l.r T3_3.l.l T4_7.r.r T5_11.l.r suffix5182 = some suffix5183 := by decide +kernel

private theorem ok_root_3_7_11_b2_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.l.r.v).add T3_3.l.r.v).add T4_7.r.l.v).add T5_11.l.l.v) T1_11.l.r T2_8.l.r T3_3.l.r T4_7.r.l T5_11.l.l suffix5183 = some suffix5184 := by decide +kernel

private theorem ok_root_3_7_11_b2_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.l.r.v).add T3_3.l.r.v).add T4_7.r.l.v).add T5_11.l.r.v) T1_11.l.r T2_8.l.r T3_3.l.r T4_7.r.l T5_11.l.r suffix5184 = some suffix5185 := by decide +kernel

private theorem ok_root_3_7_11_b2_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.l.r.v).add T3_3.l.r.v).add T4_7.r.r.v).add T5_11.l.l.v) T1_11.l.r T2_8.l.r T3_3.l.r T4_7.r.r T5_11.l.l suffix5185 = some suffix5218 := by decide +kernel

private theorem ok_root_3_7_11_b2_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.l.r.v).add T3_3.l.r.v).add T4_7.r.r.v).add T5_11.l.r.v) T1_11.l.r T2_8.l.r T3_3.l.r T4_7.r.r T5_11.l.r suffix5218 = some suffix5219 := by decide +kernel

private theorem ok_root_3_7_11_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_8.l.v).add T3_3.l.v).add T4_7.r.v).add T5_11.l.v) T1_11.l T2_8.l T3_3.l T4_7.r T5_11.l suffix4901 = some suffix5219 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_11.l T2_8.l T3_3.l T4_7.r T5_11.l suffix4902 = some suffix5219
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5078)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5006)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4970)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4904)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4903)
            · exact ok_root_3_7_11_b2_b0
            · exact ok_root_3_7_11_b2_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4937)
            · exact ok_root_3_7_11_b2_b2
            · exact ok_root_3_7_11_b2_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4972)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4971)
            · exact ok_root_3_7_11_b2_b4
            · exact ok_root_3_7_11_b2_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5005)
            · exact ok_root_3_7_11_b2_b6
            · exact ok_root_3_7_11_b2_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5042)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5008)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5007)
            · exact ok_root_3_7_11_b2_b8
            · exact ok_root_3_7_11_b2_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5041)
            · exact ok_root_3_7_11_b2_b10
            · exact ok_root_3_7_11_b2_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5044)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5043)
            · exact ok_root_3_7_11_b2_b12
            · exact ok_root_3_7_11_b2_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5077)
            · exact ok_root_3_7_11_b2_b14
            · exact ok_root_3_7_11_b2_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5147)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5114)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5080)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5079)
            · exact ok_root_3_7_11_b2_b16
            · exact ok_root_3_7_11_b2_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5113)
            · exact ok_root_3_7_11_b2_b18
            · exact ok_root_3_7_11_b2_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5115)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5115)
            · exact ok_root_3_7_11_b2_b20
            · exact ok_root_3_7_11_b2_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5146)
            · exact ok_root_3_7_11_b2_b22
            · exact ok_root_3_7_11_b2_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5183)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5149)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5148)
            · exact ok_root_3_7_11_b2_b24
            · exact ok_root_3_7_11_b2_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5182)
            · exact ok_root_3_7_11_b2_b26
            · exact ok_root_3_7_11_b2_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5185)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5184)
            · exact ok_root_3_7_11_b2_b28
            · exact ok_root_3_7_11_b2_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5218)
            · exact ok_root_3_7_11_b2_b30
            · exact ok_root_3_7_11_b2_b31

private theorem ok_root_3_7_11_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_8.l.v).add T3_3.l.v).add T4_7.r.v).add T5_11.r.v) T1_11.l T2_8.l T3_3.l T4_7.r T5_11.r suffix5219 = some suffix5228 := by decide +kernel

private theorem ok_root_3_7_11_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_8.l.v).add T3_3.r.v).add T4_7.l.v).add T5_11.l.v) T1_11.l T2_8.l T3_3.r T4_7.l T5_11.l suffix5228 = some suffix5228 := by decide +kernel

private theorem ok_root_3_7_11_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_8.l.v).add T3_3.r.v).add T4_7.l.v).add T5_11.r.v) T1_11.l T2_8.l T3_3.r T4_7.l T5_11.r suffix5228 = some suffix5228 := by decide +kernel

private theorem ok_root_3_7_11_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_8.l.v).add T3_3.r.v).add T4_7.r.v).add T5_11.l.v) T1_11.l T2_8.l T3_3.r T4_7.r T5_11.l suffix5228 = some suffix5241 := by decide +kernel

private theorem ok_root_3_7_11_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_8.l.v).add T3_3.r.v).add T4_7.r.v).add T5_11.r.v) T1_11.l T2_8.l T3_3.r T4_7.r T5_11.r suffix5241 = some suffix5242 := by decide +kernel

private theorem ok_root_3_7_11_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_8.r.v).add T3_3.l.v).add T4_7.l.v).add T5_11.l.v) T1_11.l T2_8.r T3_3.l T4_7.l T5_11.l suffix5242 = some suffix5243 := by decide +kernel

private theorem ok_root_3_7_11_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_8.r.v).add T3_3.l.v).add T4_7.l.v).add T5_11.r.v) T1_11.l T2_8.r T3_3.l T4_7.l T5_11.r suffix5243 = some suffix5243 := by decide +kernel

private theorem ok_root_3_7_11_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_8.r.v).add T3_3.l.v).add T4_7.r.v).add T5_11.l.v) T1_11.l T2_8.r T3_3.l T4_7.r T5_11.l suffix5243 = some suffix5366 := by decide +kernel

private theorem ok_root_3_7_11_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_8.r.v).add T3_3.l.v).add T4_7.r.v).add T5_11.r.v) T1_11.l T2_8.r T3_3.l T4_7.r T5_11.r suffix5366 = some suffix5367 := by decide +kernel

private theorem ok_root_3_7_11_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_8.r.v).add T3_3.r.v).add T4_7.l.v).add T5_11.l.v) T1_11.l T2_8.r T3_3.r T4_7.l T5_11.l suffix5367 = some suffix5367 := by decide +kernel

private theorem ok_root_3_7_11_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_8.r.v).add T3_3.r.v).add T4_7.l.v).add T5_11.r.v) T1_11.l T2_8.r T3_3.r T4_7.l T5_11.r suffix5367 = some suffix5367 := by decide +kernel

private theorem ok_root_3_7_11_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_8.r.v).add T3_3.r.v).add T4_7.r.v).add T5_11.l.v) T1_11.l T2_8.r T3_3.r T4_7.r T5_11.l suffix5367 = some suffix5390 := by decide +kernel

private theorem ok_root_3_7_11_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_8.r.v).add T3_3.r.v).add T4_7.r.v).add T5_11.r.v) T1_11.l T2_8.r T3_3.r T4_7.r T5_11.r suffix5390 = some suffix5391 := by decide +kernel

private theorem ok_root_3_7_11_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_8.l.v).add T3_3.l.v).add T4_7.l.v).add T5_11.l.v) T1_11.r T2_8.l T3_3.l T4_7.l T5_11.l suffix5391 = some suffix5392 := by decide +kernel

private theorem ok_root_3_7_11_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_8.l.v).add T3_3.l.v).add T4_7.l.v).add T5_11.r.v) T1_11.r T2_8.l T3_3.l T4_7.l T5_11.r suffix5392 = some suffix5392 := by decide +kernel

private theorem ok_root_3_7_11_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_8.l.v).add T3_3.l.v).add T4_7.r.v).add T5_11.l.v) T1_11.r T2_8.l T3_3.l T4_7.r T5_11.l suffix5392 = some suffix5436 := by decide +kernel

private theorem ok_root_3_7_11_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_8.l.v).add T3_3.l.v).add T4_7.r.v).add T5_11.r.v) T1_11.r T2_8.l T3_3.l T4_7.r T5_11.r suffix5436 = some suffix5437 := by decide +kernel

private theorem ok_root_3_7_11_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_8.l.v).add T3_3.r.v).add T4_7.l.v).add T5_11.l.v) T1_11.r T2_8.l T3_3.r T4_7.l T5_11.l suffix5437 = some suffix5437 := by decide +kernel

private theorem ok_root_3_7_11_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_8.l.v).add T3_3.r.v).add T4_7.l.v).add T5_11.r.v) T1_11.r T2_8.l T3_3.r T4_7.l T5_11.r suffix5437 = some suffix5437 := by decide +kernel

private theorem ok_root_3_7_11_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_8.l.v).add T3_3.r.v).add T4_7.r.v).add T5_11.l.v) T1_11.r T2_8.l T3_3.r T4_7.r T5_11.l suffix5437 = some suffix5441 := by decide +kernel

private theorem ok_root_3_7_11_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_8.l.v).add T3_3.r.v).add T4_7.r.v).add T5_11.r.v) T1_11.r T2_8.l T3_3.r T4_7.r T5_11.r suffix5441 = some suffix5441 := by decide +kernel

private theorem ok_root_3_7_11_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_8.r.v).add T3_3.l.v).add T4_7.l.v).add T5_11.l.v) T1_11.r T2_8.r T3_3.l T4_7.l T5_11.l suffix5441 = some suffix5442 := by decide +kernel

private theorem ok_root_3_7_11_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_8.r.v).add T3_3.l.v).add T4_7.l.v).add T5_11.r.v) T1_11.r T2_8.r T3_3.l T4_7.l T5_11.r suffix5442 = some suffix5442 := by decide +kernel

private theorem ok_root_3_7_11_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_8.r.v).add T3_3.l.v).add T4_7.r.v).add T5_11.l.v) T1_11.r T2_8.r T3_3.l T4_7.r T5_11.l suffix5442 = some suffix5485 := by decide +kernel

private theorem ok_root_3_7_11_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_8.r.v).add T3_3.l.v).add T4_7.r.v).add T5_11.r.v) T1_11.r T2_8.r T3_3.l T4_7.r T5_11.r suffix5485 = some suffix5486 := by decide +kernel

private theorem ok_root_3_7_11_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_8.r.v).add T3_3.r.v).add T4_7.l.v).add T5_11.l.v) T1_11.r T2_8.r T3_3.r T4_7.l T5_11.l suffix5486 = some suffix5486 := by decide +kernel

private theorem ok_root_3_7_11_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_8.r.v).add T3_3.r.v).add T4_7.l.v).add T5_11.r.v) T1_11.r T2_8.r T3_3.r T4_7.l T5_11.r suffix5486 = some suffix5486 := by decide +kernel

private theorem ok_root_3_7_11_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_8.r.v).add T3_3.r.v).add T4_7.r.v).add T5_11.l.v) T1_11.r T2_8.r T3_3.r T4_7.r T5_11.l suffix5486 = some suffix5493 := by decide +kernel

private theorem ok_root_3_7_11_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_8.r.v).add T3_3.r.v).add T4_7.r.v).add T5_11.r.v) T1_11.r T2_8.r T3_3.r T4_7.r T5_11.r suffix5493 = some suffix5494 := by decide +kernel

private theorem ok_root_3_7_11 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_11.v).add T2_8.v).add T3_3.v).add T4_7.v).add T5_11.v) T1_11 T2_8 T3_3 T4_7 T5_11 suffix4899 = some suffix5494 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_11 T2_8 T3_3 T4_7 T5_11 suffix4900 = some suffix5494
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5391)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5242)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5228)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4901)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4901)
            · exact ok_root_3_7_11_b0
            · exact ok_root_3_7_11_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5219)
            · exact ok_root_3_7_11_b2
            · exact ok_root_3_7_11_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5228)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5228)
            · exact ok_root_3_7_11_b4
            · exact ok_root_3_7_11_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5241)
            · exact ok_root_3_7_11_b6
            · exact ok_root_3_7_11_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5367)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5243)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5243)
            · exact ok_root_3_7_11_b8
            · exact ok_root_3_7_11_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5366)
            · exact ok_root_3_7_11_b10
            · exact ok_root_3_7_11_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5367)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5367)
            · exact ok_root_3_7_11_b12
            · exact ok_root_3_7_11_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5390)
            · exact ok_root_3_7_11_b14
            · exact ok_root_3_7_11_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5441)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5437)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5392)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5392)
            · exact ok_root_3_7_11_b16
            · exact ok_root_3_7_11_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5436)
            · exact ok_root_3_7_11_b18
            · exact ok_root_3_7_11_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5437)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5437)
            · exact ok_root_3_7_11_b20
            · exact ok_root_3_7_11_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5441)
            · exact ok_root_3_7_11_b22
            · exact ok_root_3_7_11_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5486)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5442)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5442)
            · exact ok_root_3_7_11_b24
            · exact ok_root_3_7_11_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5485)
            · exact ok_root_3_7_11_b26
            · exact ok_root_3_7_11_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5486)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5486)
            · exact ok_root_3_7_11_b28
            · exact ok_root_3_7_11_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5493)
            · exact ok_root_3_7_11_b30
            · exact ok_root_3_7_11_b31

private theorem ok_root_3_7 : run_root_3 T4_7 suffix3066 = some suffix5494 := by
  have h12 : allH [] run_root_3_7 suffix5494 = some suffix5494 := rfl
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
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_11.v).add T2_8.v).add T3_3.v).add T4_8.v).add v.v) T1_11 T2_8 T3_3 T4_8 v

private theorem ok_root_3_8_0 : run_root_3_8 T5_0 suffix5494 = some suffix5508 := by decide +kernel

private theorem ok_root_3_8_1 : run_root_3_8 T5_1 suffix5508 = some suffix5508 := by decide +kernel

private theorem ok_root_3_8_2 : run_root_3_8 T5_2 suffix5508 = some suffix5508 := by decide +kernel

private theorem ok_root_3_8_3 : run_root_3_8 T5_3 suffix5508 = some suffix5508 := by decide +kernel

private theorem ok_root_3_8_4 : run_root_3_8 T5_4 suffix5508 = some suffix5508 := by decide +kernel

private theorem ok_root_3_8_5 : run_root_3_8 T5_5 suffix5508 = some suffix5508 := by decide +kernel

private theorem ok_root_3_8_6 : run_root_3_8 T5_6 suffix5508 = some suffix5508 := by decide +kernel

private theorem ok_root_3_8_7 : run_root_3_8 T5_7 suffix5508 = some suffix5508 := by decide +kernel

private theorem ok_root_3_8_8 : run_root_3_8 T5_8 suffix5508 = some suffix5508 := by decide +kernel

private theorem ok_root_3_8_9 : run_root_3_8 T5_9 suffix5508 = some suffix5509 := by decide +kernel

private theorem ok_root_3_8_10_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_8.l.v).add T3_3.l.v).add T4_8.l.v).add T5_10.l.v) T1_11.l T2_8.l T3_3.l T4_8.l T5_10.l suffix5510 = some suffix5511 := by decide +kernel

private theorem ok_root_3_8_10_b1_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.l.v).add T3_3.l.l.v).add T4_8.l.l.v).add T5_10.r.l.v) T1_11.l.l T2_8.l.l T3_3.l.l T4_8.l.l T5_10.r.l suffix5512 = some suffix5545 := by decide +kernel

private theorem ok_root_3_8_10_b1_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.l.v).add T3_3.l.l.v).add T4_8.l.l.v).add T5_10.r.r.v) T1_11.l.l T2_8.l.l T3_3.l.l T4_8.l.l T5_10.r.r suffix5545 = some suffix5578 := by decide +kernel

private theorem ok_root_3_8_10_b1_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.l.v).add T3_3.l.l.v).add T4_8.l.r.v).add T5_10.r.l.v) T1_11.l.l T2_8.l.l T3_3.l.l T4_8.l.r T5_10.r.l suffix5578 = some suffix5579 := by decide +kernel

private theorem ok_root_3_8_10_b1_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.l.v).add T3_3.l.l.v).add T4_8.l.r.v).add T5_10.r.r.v) T1_11.l.l T2_8.l.l T3_3.l.l T4_8.l.r T5_10.r.r suffix5579 = some suffix5612 := by decide +kernel

private theorem ok_root_3_8_10_b1_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.l.v).add T3_3.l.r.v).add T4_8.l.l.v).add T5_10.r.l.v) T1_11.l.l T2_8.l.l T3_3.l.r T4_8.l.l T5_10.r.l suffix5612 = some suffix5645 := by decide +kernel

private theorem ok_root_3_8_10_b1_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.l.v).add T3_3.l.r.v).add T4_8.l.l.v).add T5_10.r.r.v) T1_11.l.l T2_8.l.l T3_3.l.r T4_8.l.l T5_10.r.r suffix5645 = some suffix5678 := by decide +kernel

private theorem ok_root_3_8_10_b1_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.l.v).add T3_3.l.r.v).add T4_8.l.r.v).add T5_10.r.l.v) T1_11.l.l T2_8.l.l T3_3.l.r T4_8.l.r T5_10.r.l suffix5678 = some suffix5679 := by decide +kernel

private theorem ok_root_3_8_10_b1_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.l.v).add T3_3.l.r.v).add T4_8.l.r.v).add T5_10.r.r.v) T1_11.l.l T2_8.l.l T3_3.l.r T4_8.l.r T5_10.r.r suffix5679 = some suffix5712 := by decide +kernel

private theorem ok_root_3_8_10_b1_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.r.v).add T3_3.l.l.v).add T4_8.l.l.v).add T5_10.r.l.v) T1_11.l.l T2_8.l.r T3_3.l.l T4_8.l.l T5_10.r.l suffix5712 = some suffix5745 := by decide +kernel

private theorem ok_root_3_8_10_b1_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.r.v).add T3_3.l.l.v).add T4_8.l.l.v).add T5_10.r.r.v) T1_11.l.l T2_8.l.r T3_3.l.l T4_8.l.l T5_10.r.r suffix5745 = some suffix5778 := by decide +kernel

private theorem ok_root_3_8_10_b1_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.r.v).add T3_3.l.l.v).add T4_8.l.r.v).add T5_10.r.l.v) T1_11.l.l T2_8.l.r T3_3.l.l T4_8.l.r T5_10.r.l suffix5778 = some suffix5779 := by decide +kernel

private theorem ok_root_3_8_10_b1_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.r.v).add T3_3.l.l.v).add T4_8.l.r.v).add T5_10.r.r.v) T1_11.l.l T2_8.l.r T3_3.l.l T4_8.l.r T5_10.r.r suffix5779 = some suffix5812 := by decide +kernel

private theorem ok_root_3_8_10_b1_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.r.v).add T3_3.l.r.v).add T4_8.l.l.v).add T5_10.r.l.v) T1_11.l.l T2_8.l.r T3_3.l.r T4_8.l.l T5_10.r.l suffix5812 = some suffix5845 := by decide +kernel

private theorem ok_root_3_8_10_b1_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.r.v).add T3_3.l.r.v).add T4_8.l.l.v).add T5_10.r.r.v) T1_11.l.l T2_8.l.r T3_3.l.r T4_8.l.l T5_10.r.r suffix5845 = some suffix5878 := by decide +kernel

private theorem ok_root_3_8_10_b1_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.r.v).add T3_3.l.r.v).add T4_8.l.r.v).add T5_10.r.l.v) T1_11.l.l T2_8.l.r T3_3.l.r T4_8.l.r T5_10.r.l suffix5878 = some suffix5879 := by decide +kernel

private theorem ok_root_3_8_10_b1_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.r.v).add T3_3.l.r.v).add T4_8.l.r.v).add T5_10.r.r.v) T1_11.l.l T2_8.l.r T3_3.l.r T4_8.l.r T5_10.r.r suffix5879 = some suffix5912 := by decide +kernel

private theorem ok_root_3_8_10_b1_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.l.l.v).add T3_3.l.l.v).add T4_8.l.l.v).add T5_10.r.l.v) T1_11.l.r T2_8.l.l T3_3.l.l T4_8.l.l T5_10.r.l suffix5912 = some suffix5943 := by decide +kernel

private theorem ok_root_3_8_10_b1_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.l.l.v).add T3_3.l.l.v).add T4_8.l.l.v).add T5_10.r.r.v) T1_11.l.r T2_8.l.l T3_3.l.l T4_8.l.l T5_10.r.r suffix5943 = some suffix5976 := by decide +kernel

private theorem ok_root_3_8_10_b1_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.l.l.v).add T3_3.l.l.v).add T4_8.l.r.v).add T5_10.r.l.v) T1_11.l.r T2_8.l.l T3_3.l.l T4_8.l.r T5_10.r.l suffix5976 = some suffix5977 := by decide +kernel

private theorem ok_root_3_8_10_b1_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.l.l.v).add T3_3.l.l.v).add T4_8.l.r.v).add T5_10.r.r.v) T1_11.l.r T2_8.l.l T3_3.l.l T4_8.l.r T5_10.r.r suffix5977 = some suffix5978 := by decide +kernel

private theorem ok_root_3_8_10_b1_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.l.l.v).add T3_3.l.r.v).add T4_8.l.l.v).add T5_10.r.l.v) T1_11.l.r T2_8.l.l T3_3.l.r T4_8.l.l T5_10.r.l suffix5978 = some suffix5979 := by decide +kernel

private theorem ok_root_3_8_10_b1_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.l.l.v).add T3_3.l.r.v).add T4_8.l.l.v).add T5_10.r.r.v) T1_11.l.r T2_8.l.l T3_3.l.r T4_8.l.l T5_10.r.r suffix5979 = some suffix6012 := by decide +kernel

private theorem ok_root_3_8_10_b1_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.l.l.v).add T3_3.l.r.v).add T4_8.l.r.v).add T5_10.r.l.v) T1_11.l.r T2_8.l.l T3_3.l.r T4_8.l.r T5_10.r.l suffix6012 = some suffix6013 := by decide +kernel

private theorem ok_root_3_8_10_b1_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.l.l.v).add T3_3.l.r.v).add T4_8.l.r.v).add T5_10.r.r.v) T1_11.l.r T2_8.l.l T3_3.l.r T4_8.l.r T5_10.r.r suffix6013 = some suffix6045 := by decide +kernel

private theorem ok_root_3_8_10_b1_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.l.r.v).add T3_3.l.l.v).add T4_8.l.l.v).add T5_10.r.l.v) T1_11.l.r T2_8.l.r T3_3.l.l T4_8.l.l T5_10.r.l suffix6045 = some suffix6076 := by decide +kernel

private theorem ok_root_3_8_10_b1_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.l.r.v).add T3_3.l.l.v).add T4_8.l.l.v).add T5_10.r.r.v) T1_11.l.r T2_8.l.r T3_3.l.l T4_8.l.l T5_10.r.r suffix6076 = some suffix6109 := by decide +kernel

private theorem ok_root_3_8_10_b1_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.l.r.v).add T3_3.l.l.v).add T4_8.l.r.v).add T5_10.r.l.v) T1_11.l.r T2_8.l.r T3_3.l.l T4_8.l.r T5_10.r.l suffix6109 = some suffix6110 := by decide +kernel

private theorem ok_root_3_8_10_b1_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.l.r.v).add T3_3.l.l.v).add T4_8.l.r.v).add T5_10.r.r.v) T1_11.l.r T2_8.l.r T3_3.l.l T4_8.l.r T5_10.r.r suffix6110 = some suffix6143 := by decide +kernel

private theorem ok_root_3_8_10_b1_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.l.r.v).add T3_3.l.r.v).add T4_8.l.l.v).add T5_10.r.l.v) T1_11.l.r T2_8.l.r T3_3.l.r T4_8.l.l T5_10.r.l suffix6143 = some suffix6176 := by decide +kernel

private theorem ok_root_3_8_10_b1_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.l.r.v).add T3_3.l.r.v).add T4_8.l.l.v).add T5_10.r.r.v) T1_11.l.r T2_8.l.r T3_3.l.r T4_8.l.l T5_10.r.r suffix6176 = some suffix6209 := by decide +kernel

private theorem ok_root_3_8_10_b1_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.l.r.v).add T3_3.l.r.v).add T4_8.l.r.v).add T5_10.r.l.v) T1_11.l.r T2_8.l.r T3_3.l.r T4_8.l.r T5_10.r.l suffix6209 = some suffix6210 := by decide +kernel

private theorem ok_root_3_8_10_b1_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.l.r.v).add T3_3.l.r.v).add T4_8.l.r.v).add T5_10.r.r.v) T1_11.l.r T2_8.l.r T3_3.l.r T4_8.l.r T5_10.r.r suffix6210 = some suffix6243 := by decide +kernel

private theorem ok_root_3_8_10_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_8.l.v).add T3_3.l.v).add T4_8.l.v).add T5_10.r.v) T1_11.l T2_8.l T3_3.l T4_8.l T5_10.r suffix5511 = some suffix6243 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_11.l T2_8.l T3_3.l T4_8.l T5_10.r suffix5512 = some suffix6243
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5912)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5712)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5612)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5578)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5545)
            · exact ok_root_3_8_10_b1_b0
            · exact ok_root_3_8_10_b1_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5579)
            · exact ok_root_3_8_10_b1_b2
            · exact ok_root_3_8_10_b1_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5678)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5645)
            · exact ok_root_3_8_10_b1_b4
            · exact ok_root_3_8_10_b1_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5679)
            · exact ok_root_3_8_10_b1_b6
            · exact ok_root_3_8_10_b1_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5812)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5778)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5745)
            · exact ok_root_3_8_10_b1_b8
            · exact ok_root_3_8_10_b1_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5779)
            · exact ok_root_3_8_10_b1_b10
            · exact ok_root_3_8_10_b1_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5878)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5845)
            · exact ok_root_3_8_10_b1_b12
            · exact ok_root_3_8_10_b1_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5879)
            · exact ok_root_3_8_10_b1_b14
            · exact ok_root_3_8_10_b1_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6045)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5978)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5976)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5943)
            · exact ok_root_3_8_10_b1_b16
            · exact ok_root_3_8_10_b1_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5977)
            · exact ok_root_3_8_10_b1_b18
            · exact ok_root_3_8_10_b1_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6012)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5979)
            · exact ok_root_3_8_10_b1_b20
            · exact ok_root_3_8_10_b1_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6013)
            · exact ok_root_3_8_10_b1_b22
            · exact ok_root_3_8_10_b1_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6143)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6109)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6076)
            · exact ok_root_3_8_10_b1_b24
            · exact ok_root_3_8_10_b1_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6110)
            · exact ok_root_3_8_10_b1_b26
            · exact ok_root_3_8_10_b1_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6209)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6176)
            · exact ok_root_3_8_10_b1_b28
            · exact ok_root_3_8_10_b1_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6210)
            · exact ok_root_3_8_10_b1_b30
            · exact ok_root_3_8_10_b1_b31

private theorem ok_root_3_8_10_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_8.l.v).add T3_3.l.v).add T4_8.r.v).add T5_10.l.v) T1_11.l T2_8.l T3_3.l T4_8.r T5_10.l suffix6243 = some suffix6244 := by decide +kernel

private theorem ok_root_3_8_10_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_8.l.v).add T3_3.l.v).add T4_8.r.v).add T5_10.r.v) T1_11.l T2_8.l T3_3.l T4_8.r T5_10.r suffix6244 = some suffix6288 := by decide +kernel

private theorem ok_root_3_8_10_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_8.l.v).add T3_3.r.v).add T4_8.l.v).add T5_10.l.v) T1_11.l T2_8.l T3_3.r T4_8.l T5_10.l suffix6288 = some suffix6289 := by decide +kernel

private theorem ok_root_3_8_10_b5_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.l.v).add T3_3.r.l.v).add T4_8.l.l.v).add T5_10.r.l.v) T1_11.l.l T2_8.l.l T3_3.r.l T4_8.l.l T5_10.r.l suffix6290 = some suffix6291 := by decide +kernel

private theorem ok_root_3_8_10_b5_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.l.v).add T3_3.r.l.v).add T4_8.l.l.v).add T5_10.r.r.v) T1_11.l.l T2_8.l.l T3_3.r.l T4_8.l.l T5_10.r.r suffix6291 = some suffix6324 := by decide +kernel

private theorem ok_root_3_8_10_b5_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.l.v).add T3_3.r.l.v).add T4_8.l.r.v).add T5_10.r.l.v) T1_11.l.l T2_8.l.l T3_3.r.l T4_8.l.r T5_10.r.l suffix6324 = some suffix6325 := by decide +kernel

private theorem ok_root_3_8_10_b5_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.l.v).add T3_3.r.l.v).add T4_8.l.r.v).add T5_10.r.r.v) T1_11.l.l T2_8.l.l T3_3.r.l T4_8.l.r T5_10.r.r suffix6325 = some suffix6356 := by decide +kernel

private theorem ok_root_3_8_10_b5_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.l.v).add T3_3.r.r.v).add T4_8.l.l.v).add T5_10.r.l.v) T1_11.l.l T2_8.l.l T3_3.r.r T4_8.l.l T5_10.r.l suffix6356 = some suffix6357 := by decide +kernel

private theorem ok_root_3_8_10_b5_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.l.v).add T3_3.r.r.v).add T4_8.l.l.v).add T5_10.r.r.v) T1_11.l.l T2_8.l.l T3_3.r.r T4_8.l.l T5_10.r.r suffix6357 = some suffix6358 := by decide +kernel

private theorem ok_root_3_8_10_b5_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.l.v).add T3_3.r.r.v).add T4_8.l.r.v).add T5_10.r.l.v) T1_11.l.l T2_8.l.l T3_3.r.r T4_8.l.r T5_10.r.l suffix6358 = some suffix6358 := by decide +kernel

private theorem ok_root_3_8_10_b5_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.l.v).add T3_3.r.r.v).add T4_8.l.r.v).add T5_10.r.r.v) T1_11.l.l T2_8.l.l T3_3.r.r T4_8.l.r T5_10.r.r suffix6358 = some suffix6359 := by decide +kernel

private theorem ok_root_3_8_10_b5_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.r.v).add T3_3.r.l.v).add T4_8.l.l.v).add T5_10.r.l.v) T1_11.l.l T2_8.l.r T3_3.r.l T4_8.l.l T5_10.r.l suffix6359 = some suffix6360 := by decide +kernel

private theorem ok_root_3_8_10_b5_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.r.v).add T3_3.r.l.v).add T4_8.l.l.v).add T5_10.r.r.v) T1_11.l.l T2_8.l.r T3_3.r.l T4_8.l.l T5_10.r.r suffix6360 = some suffix6393 := by decide +kernel

private theorem ok_root_3_8_10_b5_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.r.v).add T3_3.r.l.v).add T4_8.l.r.v).add T5_10.r.l.v) T1_11.l.l T2_8.l.r T3_3.r.l T4_8.l.r T5_10.r.l suffix6393 = some suffix6394 := by decide +kernel

private theorem ok_root_3_8_10_b5_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.r.v).add T3_3.r.l.v).add T4_8.l.r.v).add T5_10.r.r.v) T1_11.l.l T2_8.l.r T3_3.r.l T4_8.l.r T5_10.r.r suffix6394 = some suffix6427 := by decide +kernel

private theorem ok_root_3_8_10_b5_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.r.v).add T3_3.r.r.v).add T4_8.l.l.v).add T5_10.r.l.v) T1_11.l.l T2_8.l.r T3_3.r.r T4_8.l.l T5_10.r.l suffix6427 = some suffix6428 := by decide +kernel

private theorem ok_root_3_8_10_b5_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.r.v).add T3_3.r.r.v).add T4_8.l.l.v).add T5_10.r.r.v) T1_11.l.l T2_8.l.r T3_3.r.r T4_8.l.l T5_10.r.r suffix6428 = some suffix6429 := by decide +kernel

private theorem ok_root_3_8_10_b5_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.r.v).add T3_3.r.r.v).add T4_8.l.r.v).add T5_10.r.l.v) T1_11.l.l T2_8.l.r T3_3.r.r T4_8.l.r T5_10.r.l suffix6429 = some suffix6430 := by decide +kernel

private theorem ok_root_3_8_10_b5_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.r.v).add T3_3.r.r.v).add T4_8.l.r.v).add T5_10.r.r.v) T1_11.l.l T2_8.l.r T3_3.r.r T4_8.l.r T5_10.r.r suffix6430 = some suffix6431 := by decide +kernel

private theorem ok_root_3_8_10_b5_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.l.l.v).add T3_3.r.l.v).add T4_8.l.l.v).add T5_10.r.l.v) T1_11.l.r T2_8.l.l T3_3.r.l T4_8.l.l T5_10.r.l suffix6431 = some suffix6432 := by decide +kernel

private theorem ok_root_3_8_10_b5_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.l.l.v).add T3_3.r.l.v).add T4_8.l.l.v).add T5_10.r.r.v) T1_11.l.r T2_8.l.l T3_3.r.l T4_8.l.l T5_10.r.r suffix6432 = some suffix6450 := by decide +kernel

private theorem ok_root_3_8_10_b5_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.l.l.v).add T3_3.r.l.v).add T4_8.l.r.v).add T5_10.r.l.v) T1_11.l.r T2_8.l.l T3_3.r.l T4_8.l.r T5_10.r.l suffix6450 = some suffix6451 := by decide +kernel

private theorem ok_root_3_8_10_b5_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.l.l.v).add T3_3.r.l.v).add T4_8.l.r.v).add T5_10.r.r.v) T1_11.l.r T2_8.l.l T3_3.r.l T4_8.l.r T5_10.r.r suffix6451 = some suffix6474 := by decide +kernel

private theorem ok_root_3_8_10_b5_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.l.l.v).add T3_3.r.r.v).add T4_8.l.l.v).add T5_10.r.l.v) T1_11.l.r T2_8.l.l T3_3.r.r T4_8.l.l T5_10.r.l suffix6474 = some suffix6474 := by decide +kernel

private theorem ok_root_3_8_10_b5_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.l.l.v).add T3_3.r.r.v).add T4_8.l.l.v).add T5_10.r.r.v) T1_11.l.r T2_8.l.l T3_3.r.r T4_8.l.l T5_10.r.r suffix6474 = some suffix6475 := by decide +kernel

private theorem ok_root_3_8_10_b5_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.l.l.v).add T3_3.r.r.v).add T4_8.l.r.v).add T5_10.r.l.v) T1_11.l.r T2_8.l.l T3_3.r.r T4_8.l.r T5_10.r.l suffix6475 = some suffix6475 := by decide +kernel

private theorem ok_root_3_8_10_b5_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.l.l.v).add T3_3.r.r.v).add T4_8.l.r.v).add T5_10.r.r.v) T1_11.l.r T2_8.l.l T3_3.r.r T4_8.l.r T5_10.r.r suffix6475 = some suffix6476 := by decide +kernel

private theorem ok_root_3_8_10_b5_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.l.r.v).add T3_3.r.l.v).add T4_8.l.l.v).add T5_10.r.l.v) T1_11.l.r T2_8.l.r T3_3.r.l T4_8.l.l T5_10.r.l suffix6476 = some suffix6477 := by decide +kernel

private theorem ok_root_3_8_10_b5_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.l.r.v).add T3_3.r.l.v).add T4_8.l.l.v).add T5_10.r.r.v) T1_11.l.r T2_8.l.r T3_3.r.l T4_8.l.l T5_10.r.r suffix6477 = some suffix6509 := by decide +kernel

private theorem ok_root_3_8_10_b5_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.l.r.v).add T3_3.r.l.v).add T4_8.l.r.v).add T5_10.r.l.v) T1_11.l.r T2_8.l.r T3_3.r.l T4_8.l.r T5_10.r.l suffix6509 = some suffix6510 := by decide +kernel

private theorem ok_root_3_8_10_b5_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.l.r.v).add T3_3.r.l.v).add T4_8.l.r.v).add T5_10.r.r.v) T1_11.l.r T2_8.l.r T3_3.r.l T4_8.l.r T5_10.r.r suffix6510 = some suffix6543 := by decide +kernel

private theorem ok_root_3_8_10_b5_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.l.r.v).add T3_3.r.r.v).add T4_8.l.l.v).add T5_10.r.l.v) T1_11.l.r T2_8.l.r T3_3.r.r T4_8.l.l T5_10.r.l suffix6543 = some suffix6544 := by decide +kernel

private theorem ok_root_3_8_10_b5_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.l.r.v).add T3_3.r.r.v).add T4_8.l.l.v).add T5_10.r.r.v) T1_11.l.r T2_8.l.r T3_3.r.r T4_8.l.l T5_10.r.r suffix6544 = some suffix6545 := by decide +kernel

private theorem ok_root_3_8_10_b5_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.l.r.v).add T3_3.r.r.v).add T4_8.l.r.v).add T5_10.r.l.v) T1_11.l.r T2_8.l.r T3_3.r.r T4_8.l.r T5_10.r.l suffix6545 = some suffix6546 := by decide +kernel

private theorem ok_root_3_8_10_b5_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.l.r.v).add T3_3.r.r.v).add T4_8.l.r.v).add T5_10.r.r.v) T1_11.l.r T2_8.l.r T3_3.r.r T4_8.l.r T5_10.r.r suffix6546 = some suffix6547 := by decide +kernel

private theorem ok_root_3_8_10_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_8.l.v).add T3_3.r.v).add T4_8.l.v).add T5_10.r.v) T1_11.l T2_8.l T3_3.r T4_8.l T5_10.r suffix6289 = some suffix6547 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_11.l T2_8.l T3_3.r T4_8.l T5_10.r suffix6290 = some suffix6547
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6431)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6359)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6356)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6324)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6291)
            · exact ok_root_3_8_10_b5_b0
            · exact ok_root_3_8_10_b5_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6325)
            · exact ok_root_3_8_10_b5_b2
            · exact ok_root_3_8_10_b5_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6358)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6357)
            · exact ok_root_3_8_10_b5_b4
            · exact ok_root_3_8_10_b5_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6358)
            · exact ok_root_3_8_10_b5_b6
            · exact ok_root_3_8_10_b5_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6427)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6393)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6360)
            · exact ok_root_3_8_10_b5_b8
            · exact ok_root_3_8_10_b5_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6394)
            · exact ok_root_3_8_10_b5_b10
            · exact ok_root_3_8_10_b5_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6429)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6428)
            · exact ok_root_3_8_10_b5_b12
            · exact ok_root_3_8_10_b5_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6430)
            · exact ok_root_3_8_10_b5_b14
            · exact ok_root_3_8_10_b5_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6476)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6474)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6450)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6432)
            · exact ok_root_3_8_10_b5_b16
            · exact ok_root_3_8_10_b5_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6451)
            · exact ok_root_3_8_10_b5_b18
            · exact ok_root_3_8_10_b5_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6475)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6474)
            · exact ok_root_3_8_10_b5_b20
            · exact ok_root_3_8_10_b5_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6475)
            · exact ok_root_3_8_10_b5_b22
            · exact ok_root_3_8_10_b5_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6543)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6509)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6477)
            · exact ok_root_3_8_10_b5_b24
            · exact ok_root_3_8_10_b5_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6510)
            · exact ok_root_3_8_10_b5_b26
            · exact ok_root_3_8_10_b5_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6545)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6544)
            · exact ok_root_3_8_10_b5_b28
            · exact ok_root_3_8_10_b5_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6546)
            · exact ok_root_3_8_10_b5_b30
            · exact ok_root_3_8_10_b5_b31

private theorem ok_root_3_8_10_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_8.l.v).add T3_3.r.v).add T4_8.r.v).add T5_10.l.v) T1_11.l T2_8.l T3_3.r T4_8.r T5_10.l suffix6547 = some suffix6547 := by decide +kernel

private theorem ok_root_3_8_10_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_8.l.v).add T3_3.r.v).add T4_8.r.v).add T5_10.r.v) T1_11.l T2_8.l T3_3.r T4_8.r T5_10.r suffix6547 = some suffix6564 := by decide +kernel

private theorem ok_root_3_8_10_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_8.r.v).add T3_3.l.v).add T4_8.l.v).add T5_10.l.v) T1_11.l T2_8.r T3_3.l T4_8.l T5_10.l suffix6564 = some suffix6565 := by decide +kernel

private theorem ok_root_3_8_10_b9_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.r.l.v).add T3_3.l.l.v).add T4_8.l.l.v).add T5_10.r.l.v) T1_11.l.l T2_8.r.l T3_3.l.l T4_8.l.l T5_10.r.l suffix6566 = some suffix6583 := by decide +kernel

private theorem ok_root_3_8_10_b9_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.r.l.v).add T3_3.l.l.v).add T4_8.l.l.v).add T5_10.r.r.v) T1_11.l.l T2_8.r.l T3_3.l.l T4_8.l.l T5_10.r.r suffix6583 = some suffix6615 := by decide +kernel

private theorem ok_root_3_8_10_b9_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.r.l.v).add T3_3.l.l.v).add T4_8.l.r.v).add T5_10.r.l.v) T1_11.l.l T2_8.r.l T3_3.l.l T4_8.l.r T5_10.r.l suffix6615 = some suffix6616 := by decide +kernel

private theorem ok_root_3_8_10_b9_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.r.l.v).add T3_3.l.l.v).add T4_8.l.r.v).add T5_10.r.r.v) T1_11.l.l T2_8.r.l T3_3.l.l T4_8.l.r T5_10.r.r suffix6616 = some suffix6636 := by decide +kernel

private theorem ok_root_3_8_10_b9_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.r.l.v).add T3_3.l.r.v).add T4_8.l.l.v).add T5_10.r.l.v) T1_11.l.l T2_8.r.l T3_3.l.r T4_8.l.l T5_10.r.l suffix6636 = some suffix6659 := by decide +kernel

private theorem ok_root_3_8_10_b9_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.r.l.v).add T3_3.l.r.v).add T4_8.l.l.v).add T5_10.r.r.v) T1_11.l.l T2_8.r.l T3_3.l.r T4_8.l.l T5_10.r.r suffix6659 = some suffix6692 := by decide +kernel

private theorem ok_root_3_8_10_b9_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.r.l.v).add T3_3.l.r.v).add T4_8.l.r.v).add T5_10.r.l.v) T1_11.l.l T2_8.r.l T3_3.l.r T4_8.l.r T5_10.r.l suffix6692 = some suffix6693 := by decide +kernel

private theorem ok_root_3_8_10_b9_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.r.l.v).add T3_3.l.r.v).add T4_8.l.r.v).add T5_10.r.r.v) T1_11.l.l T2_8.r.l T3_3.l.r T4_8.l.r T5_10.r.r suffix6693 = some suffix6725 := by decide +kernel

private theorem ok_root_3_8_10_b9_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.r.r.v).add T3_3.l.l.v).add T4_8.l.l.v).add T5_10.r.l.v) T1_11.l.l T2_8.r.r T3_3.l.l T4_8.l.l T5_10.r.l suffix6725 = some suffix6726 := by decide +kernel

private theorem ok_root_3_8_10_b9_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.r.r.v).add T3_3.l.l.v).add T4_8.l.l.v).add T5_10.r.r.v) T1_11.l.l T2_8.r.r T3_3.l.l T4_8.l.l T5_10.r.r suffix6726 = some suffix6727 := by decide +kernel

private theorem ok_root_3_8_10_b9_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.r.r.v).add T3_3.l.l.v).add T4_8.l.r.v).add T5_10.r.l.v) T1_11.l.l T2_8.r.r T3_3.l.l T4_8.l.r T5_10.r.l suffix6727 = some suffix6727 := by decide +kernel

private theorem ok_root_3_8_10_b9_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.r.r.v).add T3_3.l.l.v).add T4_8.l.r.v).add T5_10.r.r.v) T1_11.l.l T2_8.r.r T3_3.l.l T4_8.l.r T5_10.r.r suffix6727 = some suffix6728 := by decide +kernel

private theorem ok_root_3_8_10_b9_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.r.r.v).add T3_3.l.r.v).add T4_8.l.l.v).add T5_10.r.l.v) T1_11.l.l T2_8.r.r T3_3.l.r T4_8.l.l T5_10.r.l suffix6728 = some suffix6729 := by decide +kernel

private theorem ok_root_3_8_10_b9_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.r.r.v).add T3_3.l.r.v).add T4_8.l.l.v).add T5_10.r.r.v) T1_11.l.l T2_8.r.r T3_3.l.r T4_8.l.l T5_10.r.r suffix6729 = some suffix6742 := by decide +kernel

private theorem ok_root_3_8_10_b9_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.r.r.v).add T3_3.l.r.v).add T4_8.l.r.v).add T5_10.r.l.v) T1_11.l.l T2_8.r.r T3_3.l.r T4_8.l.r T5_10.r.l suffix6742 = some suffix6743 := by decide +kernel

private theorem ok_root_3_8_10_b9_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.r.r.v).add T3_3.l.r.v).add T4_8.l.r.v).add T5_10.r.r.v) T1_11.l.l T2_8.r.r T3_3.l.r T4_8.l.r T5_10.r.r suffix6743 = some suffix6744 := by decide +kernel

private theorem ok_root_3_8_10_b9_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.r.l.v).add T3_3.l.l.v).add T4_8.l.l.v).add T5_10.r.l.v) T1_11.l.r T2_8.r.l T3_3.l.l T4_8.l.l T5_10.r.l suffix6744 = some suffix6763 := by decide +kernel

private theorem ok_root_3_8_10_b9_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.r.l.v).add T3_3.l.l.v).add T4_8.l.l.v).add T5_10.r.r.v) T1_11.l.r T2_8.r.l T3_3.l.l T4_8.l.l T5_10.r.r suffix6763 = some suffix6796 := by decide +kernel

private theorem ok_root_3_8_10_b9_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.r.l.v).add T3_3.l.l.v).add T4_8.l.r.v).add T5_10.r.l.v) T1_11.l.r T2_8.r.l T3_3.l.l T4_8.l.r T5_10.r.l suffix6796 = some suffix6797 := by decide +kernel

private theorem ok_root_3_8_10_b9_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.r.l.v).add T3_3.l.l.v).add T4_8.l.r.v).add T5_10.r.r.v) T1_11.l.r T2_8.r.l T3_3.l.l T4_8.l.r T5_10.r.r suffix6797 = some suffix6798 := by decide +kernel

private theorem ok_root_3_8_10_b9_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.r.l.v).add T3_3.l.r.v).add T4_8.l.l.v).add T5_10.r.l.v) T1_11.l.r T2_8.r.l T3_3.l.r T4_8.l.l T5_10.r.l suffix6798 = some suffix6826 := by decide +kernel

private theorem ok_root_3_8_10_b9_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.r.l.v).add T3_3.l.r.v).add T4_8.l.l.v).add T5_10.r.r.v) T1_11.l.r T2_8.r.l T3_3.l.r T4_8.l.l T5_10.r.r suffix6826 = some suffix6859 := by decide +kernel

private theorem ok_root_3_8_10_b9_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.r.l.v).add T3_3.l.r.v).add T4_8.l.r.v).add T5_10.r.l.v) T1_11.l.r T2_8.r.l T3_3.l.r T4_8.l.r T5_10.r.l suffix6859 = some suffix6860 := by decide +kernel

private theorem ok_root_3_8_10_b9_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.r.l.v).add T3_3.l.r.v).add T4_8.l.r.v).add T5_10.r.r.v) T1_11.l.r T2_8.r.l T3_3.l.r T4_8.l.r T5_10.r.r suffix6860 = some suffix6893 := by decide +kernel

private theorem ok_root_3_8_10_b9_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.r.r.v).add T3_3.l.l.v).add T4_8.l.l.v).add T5_10.r.l.v) T1_11.l.r T2_8.r.r T3_3.l.l T4_8.l.l T5_10.r.l suffix6893 = some suffix6894 := by decide +kernel

private theorem ok_root_3_8_10_b9_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.r.r.v).add T3_3.l.l.v).add T4_8.l.l.v).add T5_10.r.r.v) T1_11.l.r T2_8.r.r T3_3.l.l T4_8.l.l T5_10.r.r suffix6894 = some suffix6901 := by decide +kernel

private theorem ok_root_3_8_10_b9_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.r.r.v).add T3_3.l.l.v).add T4_8.l.r.v).add T5_10.r.l.v) T1_11.l.r T2_8.r.r T3_3.l.l T4_8.l.r T5_10.r.l suffix6901 = some suffix6901 := by decide +kernel

private theorem ok_root_3_8_10_b9_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.r.r.v).add T3_3.l.l.v).add T4_8.l.r.v).add T5_10.r.r.v) T1_11.l.r T2_8.r.r T3_3.l.l T4_8.l.r T5_10.r.r suffix6901 = some suffix6902 := by decide +kernel

private theorem ok_root_3_8_10_b9_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.r.r.v).add T3_3.l.r.v).add T4_8.l.l.v).add T5_10.r.l.v) T1_11.l.r T2_8.r.r T3_3.l.r T4_8.l.l T5_10.r.l suffix6902 = some suffix6903 := by decide +kernel

private theorem ok_root_3_8_10_b9_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.r.r.v).add T3_3.l.r.v).add T4_8.l.l.v).add T5_10.r.r.v) T1_11.l.r T2_8.r.r T3_3.l.r T4_8.l.l T5_10.r.r suffix6903 = some suffix6923 := by decide +kernel

private theorem ok_root_3_8_10_b9_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.r.r.v).add T3_3.l.r.v).add T4_8.l.r.v).add T5_10.r.l.v) T1_11.l.r T2_8.r.r T3_3.l.r T4_8.l.r T5_10.r.l suffix6923 = some suffix6924 := by decide +kernel

private theorem ok_root_3_8_10_b9_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.r.r.v).add T3_3.l.r.v).add T4_8.l.r.v).add T5_10.r.r.v) T1_11.l.r T2_8.r.r T3_3.l.r T4_8.l.r T5_10.r.r suffix6924 = some suffix6941 := by decide +kernel

private theorem ok_root_3_8_10_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_8.r.v).add T3_3.l.v).add T4_8.l.v).add T5_10.r.v) T1_11.l T2_8.r T3_3.l T4_8.l T5_10.r suffix6565 = some suffix6941 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_11.l T2_8.r T3_3.l T4_8.l T5_10.r suffix6566 = some suffix6941
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6744)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6725)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6636)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6615)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6583)
            · exact ok_root_3_8_10_b9_b0
            · exact ok_root_3_8_10_b9_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6616)
            · exact ok_root_3_8_10_b9_b2
            · exact ok_root_3_8_10_b9_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6692)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6659)
            · exact ok_root_3_8_10_b9_b4
            · exact ok_root_3_8_10_b9_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6693)
            · exact ok_root_3_8_10_b9_b6
            · exact ok_root_3_8_10_b9_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6728)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6727)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6726)
            · exact ok_root_3_8_10_b9_b8
            · exact ok_root_3_8_10_b9_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6727)
            · exact ok_root_3_8_10_b9_b10
            · exact ok_root_3_8_10_b9_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6742)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6729)
            · exact ok_root_3_8_10_b9_b12
            · exact ok_root_3_8_10_b9_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6743)
            · exact ok_root_3_8_10_b9_b14
            · exact ok_root_3_8_10_b9_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6893)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6798)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6796)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6763)
            · exact ok_root_3_8_10_b9_b16
            · exact ok_root_3_8_10_b9_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6797)
            · exact ok_root_3_8_10_b9_b18
            · exact ok_root_3_8_10_b9_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6859)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6826)
            · exact ok_root_3_8_10_b9_b20
            · exact ok_root_3_8_10_b9_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6860)
            · exact ok_root_3_8_10_b9_b22
            · exact ok_root_3_8_10_b9_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6902)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6901)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6894)
            · exact ok_root_3_8_10_b9_b24
            · exact ok_root_3_8_10_b9_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6901)
            · exact ok_root_3_8_10_b9_b26
            · exact ok_root_3_8_10_b9_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6923)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6903)
            · exact ok_root_3_8_10_b9_b28
            · exact ok_root_3_8_10_b9_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6924)
            · exact ok_root_3_8_10_b9_b30
            · exact ok_root_3_8_10_b9_b31

private theorem ok_root_3_8_10_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_8.r.v).add T3_3.l.v).add T4_8.r.v).add T5_10.l.v) T1_11.l T2_8.r T3_3.l T4_8.r T5_10.l suffix6941 = some suffix6941 := by decide +kernel

private theorem ok_root_3_8_10_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_8.r.v).add T3_3.l.v).add T4_8.r.v).add T5_10.r.v) T1_11.l T2_8.r T3_3.l T4_8.r T5_10.r suffix6941 = some suffix6952 := by decide +kernel

private theorem ok_root_3_8_10_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_8.r.v).add T3_3.r.v).add T4_8.l.v).add T5_10.l.v) T1_11.l T2_8.r T3_3.r T4_8.l T5_10.l suffix6952 = some suffix6953 := by decide +kernel

private theorem ok_root_3_8_10_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_8.r.v).add T3_3.r.v).add T4_8.l.v).add T5_10.r.v) T1_11.l T2_8.r T3_3.r T4_8.l T5_10.r suffix6953 = some suffix7175 := by decide +kernel

private theorem ok_root_3_8_10_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_8.r.v).add T3_3.r.v).add T4_8.r.v).add T5_10.l.v) T1_11.l T2_8.r T3_3.r T4_8.r T5_10.l suffix7175 = some suffix7176 := by decide +kernel

private theorem ok_root_3_8_10_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_8.r.v).add T3_3.r.v).add T4_8.r.v).add T5_10.r.v) T1_11.l T2_8.r T3_3.r T4_8.r T5_10.r suffix7176 = some suffix7195 := by decide +kernel

private theorem ok_root_3_8_10_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_8.l.v).add T3_3.l.v).add T4_8.l.v).add T5_10.l.v) T1_11.r T2_8.l T3_3.l T4_8.l T5_10.l suffix7195 = some suffix7196 := by decide +kernel

private theorem ok_root_3_8_10_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_8.l.v).add T3_3.l.v).add T4_8.l.v).add T5_10.r.v) T1_11.r T2_8.l T3_3.l T4_8.l T5_10.r suffix7196 = some suffix7284 := by decide +kernel

private theorem ok_root_3_8_10_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_8.l.v).add T3_3.l.v).add T4_8.r.v).add T5_10.l.v) T1_11.r T2_8.l T3_3.l T4_8.r T5_10.l suffix7284 = some suffix7284 := by decide +kernel

private theorem ok_root_3_8_10_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_8.l.v).add T3_3.l.v).add T4_8.r.v).add T5_10.r.v) T1_11.r T2_8.l T3_3.l T4_8.r T5_10.r suffix7284 = some suffix7285 := by decide +kernel

private theorem ok_root_3_8_10_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_8.l.v).add T3_3.r.v).add T4_8.l.v).add T5_10.l.v) T1_11.r T2_8.l T3_3.r T4_8.l T5_10.l suffix7285 = some suffix7286 := by decide +kernel

private theorem ok_root_3_8_10_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_8.l.v).add T3_3.r.v).add T4_8.l.v).add T5_10.r.v) T1_11.r T2_8.l T3_3.r T4_8.l T5_10.r suffix7286 = some suffix7308 := by decide +kernel

private theorem ok_root_3_8_10_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_8.l.v).add T3_3.r.v).add T4_8.r.v).add T5_10.l.v) T1_11.r T2_8.l T3_3.r T4_8.r T5_10.l suffix7308 = some suffix7308 := by decide +kernel

private theorem ok_root_3_8_10_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_8.l.v).add T3_3.r.v).add T4_8.r.v).add T5_10.r.v) T1_11.r T2_8.l T3_3.r T4_8.r T5_10.r suffix7308 = some suffix7312 := by decide +kernel

private theorem ok_root_3_8_10_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_8.r.v).add T3_3.l.v).add T4_8.l.v).add T5_10.l.v) T1_11.r T2_8.r T3_3.l T4_8.l T5_10.l suffix7312 = some suffix7313 := by decide +kernel

private theorem ok_root_3_8_10_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_8.r.v).add T3_3.l.v).add T4_8.l.v).add T5_10.r.v) T1_11.r T2_8.r T3_3.l T4_8.l T5_10.r suffix7313 = some suffix7431 := by decide +kernel

private theorem ok_root_3_8_10_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_8.r.v).add T3_3.l.v).add T4_8.r.v).add T5_10.l.v) T1_11.r T2_8.r T3_3.l T4_8.r T5_10.l suffix7431 = some suffix7431 := by decide +kernel

private theorem ok_root_3_8_10_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_8.r.v).add T3_3.l.v).add T4_8.r.v).add T5_10.r.v) T1_11.r T2_8.r T3_3.l T4_8.r T5_10.r suffix7431 = some suffix7432 := by decide +kernel

private theorem ok_root_3_8_10_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_8.r.v).add T3_3.r.v).add T4_8.l.v).add T5_10.l.v) T1_11.r T2_8.r T3_3.r T4_8.l T5_10.l suffix7432 = some suffix7433 := by decide +kernel

private theorem ok_root_3_8_10_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_8.r.v).add T3_3.r.v).add T4_8.l.v).add T5_10.r.v) T1_11.r T2_8.r T3_3.r T4_8.l T5_10.r suffix7433 = some suffix7528 := by decide +kernel

private theorem ok_root_3_8_10_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_8.r.v).add T3_3.r.v).add T4_8.r.v).add T5_10.l.v) T1_11.r T2_8.r T3_3.r T4_8.r T5_10.l suffix7528 = some suffix7529 := by decide +kernel

private theorem ok_root_3_8_10_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_8.r.v).add T3_3.r.v).add T4_8.r.v).add T5_10.r.v) T1_11.r T2_8.r T3_3.r T4_8.r T5_10.r suffix7529 = some suffix7542 := by decide +kernel

private theorem ok_root_3_8_10 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_11.v).add T2_8.v).add T3_3.v).add T4_8.v).add T5_10.v) T1_11 T2_8 T3_3 T4_8 T5_10 suffix5509 = some suffix7542 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_11 T2_8 T3_3 T4_8 T5_10 suffix5510 = some suffix7542
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7195)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6564)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6288)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6243)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5511)
            · exact ok_root_3_8_10_b0
            · exact ok_root_3_8_10_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6244)
            · exact ok_root_3_8_10_b2
            · exact ok_root_3_8_10_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6547)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6289)
            · exact ok_root_3_8_10_b4
            · exact ok_root_3_8_10_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6547)
            · exact ok_root_3_8_10_b6
            · exact ok_root_3_8_10_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6952)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6941)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6565)
            · exact ok_root_3_8_10_b8
            · exact ok_root_3_8_10_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6941)
            · exact ok_root_3_8_10_b10
            · exact ok_root_3_8_10_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7175)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6953)
            · exact ok_root_3_8_10_b12
            · exact ok_root_3_8_10_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7176)
            · exact ok_root_3_8_10_b14
            · exact ok_root_3_8_10_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7312)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7285)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7284)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7196)
            · exact ok_root_3_8_10_b16
            · exact ok_root_3_8_10_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7284)
            · exact ok_root_3_8_10_b18
            · exact ok_root_3_8_10_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7308)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7286)
            · exact ok_root_3_8_10_b20
            · exact ok_root_3_8_10_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7308)
            · exact ok_root_3_8_10_b22
            · exact ok_root_3_8_10_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7432)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7431)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7313)
            · exact ok_root_3_8_10_b24
            · exact ok_root_3_8_10_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7431)
            · exact ok_root_3_8_10_b26
            · exact ok_root_3_8_10_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7528)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7433)
            · exact ok_root_3_8_10_b28
            · exact ok_root_3_8_10_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7529)
            · exact ok_root_3_8_10_b30
            · exact ok_root_3_8_10_b31

private theorem ok_root_3_8_11_b0_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.l.v).add T3_3.l.l.v).add T4_8.l.l.v).add T5_11.l.l.v) T1_11.l.l T2_8.l.l T3_3.l.l T4_8.l.l T5_11.l.l suffix7544 = some suffix7577 := by decide +kernel

private theorem ok_root_3_8_11_b0_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.l.v).add T3_3.l.l.v).add T4_8.l.l.v).add T5_11.l.r.v) T1_11.l.l T2_8.l.l T3_3.l.l T4_8.l.l T5_11.l.r suffix7577 = some suffix7610 := by decide +kernel

private theorem ok_root_3_8_11_b0_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.l.v).add T3_3.l.l.v).add T4_8.l.r.v).add T5_11.l.l.v) T1_11.l.l T2_8.l.l T3_3.l.l T4_8.l.r T5_11.l.l suffix7610 = some suffix7643 := by decide +kernel

private theorem ok_root_3_8_11_b0_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.l.v).add T3_3.l.l.v).add T4_8.l.r.v).add T5_11.l.r.v) T1_11.l.l T2_8.l.l T3_3.l.l T4_8.l.r T5_11.l.r suffix7643 = some suffix7676 := by decide +kernel

private theorem ok_root_3_8_11_b0_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.l.v).add T3_3.l.r.v).add T4_8.l.l.v).add T5_11.l.l.v) T1_11.l.l T2_8.l.l T3_3.l.r T4_8.l.l T5_11.l.l suffix7676 = some suffix7709 := by decide +kernel

private theorem ok_root_3_8_11_b0_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.l.v).add T3_3.l.r.v).add T4_8.l.l.v).add T5_11.l.r.v) T1_11.l.l T2_8.l.l T3_3.l.r T4_8.l.l T5_11.l.r suffix7709 = some suffix7742 := by decide +kernel

private theorem ok_root_3_8_11_b0_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.l.v).add T3_3.l.r.v).add T4_8.l.r.v).add T5_11.l.l.v) T1_11.l.l T2_8.l.l T3_3.l.r T4_8.l.r T5_11.l.l suffix7742 = some suffix7775 := by decide +kernel

private theorem ok_root_3_8_11_b0_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.l.v).add T3_3.l.r.v).add T4_8.l.r.v).add T5_11.l.r.v) T1_11.l.l T2_8.l.l T3_3.l.r T4_8.l.r T5_11.l.r suffix7775 = some suffix7808 := by decide +kernel

private theorem ok_root_3_8_11_b0_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.r.v).add T3_3.l.l.v).add T4_8.l.l.v).add T5_11.l.l.v) T1_11.l.l T2_8.l.r T3_3.l.l T4_8.l.l T5_11.l.l suffix7808 = some suffix7841 := by decide +kernel

private theorem ok_root_3_8_11_b0_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.r.v).add T3_3.l.l.v).add T4_8.l.l.v).add T5_11.l.r.v) T1_11.l.l T2_8.l.r T3_3.l.l T4_8.l.l T5_11.l.r suffix7841 = some suffix7874 := by decide +kernel

private theorem ok_root_3_8_11_b0_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.r.v).add T3_3.l.l.v).add T4_8.l.r.v).add T5_11.l.l.v) T1_11.l.l T2_8.l.r T3_3.l.l T4_8.l.r T5_11.l.l suffix7874 = some suffix7907 := by decide +kernel

private theorem ok_root_3_8_11_b0_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.r.v).add T3_3.l.l.v).add T4_8.l.r.v).add T5_11.l.r.v) T1_11.l.l T2_8.l.r T3_3.l.l T4_8.l.r T5_11.l.r suffix7907 = some suffix7940 := by decide +kernel

private theorem ok_root_3_8_11_b0_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.r.v).add T3_3.l.r.v).add T4_8.l.l.v).add T5_11.l.l.v) T1_11.l.l T2_8.l.r T3_3.l.r T4_8.l.l T5_11.l.l suffix7940 = some suffix7973 := by decide +kernel

private theorem ok_root_3_8_11_b0_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.r.v).add T3_3.l.r.v).add T4_8.l.l.v).add T5_11.l.r.v) T1_11.l.l T2_8.l.r T3_3.l.r T4_8.l.l T5_11.l.r suffix7973 = some suffix8006 := by decide +kernel

private theorem ok_root_3_8_11_b0_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.r.v).add T3_3.l.r.v).add T4_8.l.r.v).add T5_11.l.l.v) T1_11.l.l T2_8.l.r T3_3.l.r T4_8.l.r T5_11.l.l suffix8006 = some suffix8039 := by decide +kernel

private theorem ok_root_3_8_11_b0_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.r.v).add T3_3.l.r.v).add T4_8.l.r.v).add T5_11.l.r.v) T1_11.l.l T2_8.l.r T3_3.l.r T4_8.l.r T5_11.l.r suffix8039 = some suffix8072 := by decide +kernel

private theorem ok_root_3_8_11_b0_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.l.l.v).add T3_3.l.l.v).add T4_8.l.l.v).add T5_11.l.l.v) T1_11.l.r T2_8.l.l T3_3.l.l T4_8.l.l T5_11.l.l suffix8072 = some suffix8105 := by decide +kernel

private theorem ok_root_3_8_11_b0_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.l.l.v).add T3_3.l.l.v).add T4_8.l.l.v).add T5_11.l.r.v) T1_11.l.r T2_8.l.l T3_3.l.l T4_8.l.l T5_11.l.r suffix8105 = some suffix8106 := by decide +kernel

private theorem ok_root_3_8_11_b0_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.l.l.v).add T3_3.l.l.v).add T4_8.l.r.v).add T5_11.l.l.v) T1_11.l.r T2_8.l.l T3_3.l.l T4_8.l.r T5_11.l.l suffix8106 = some suffix8139 := by decide +kernel

private theorem ok_root_3_8_11_b0_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.l.l.v).add T3_3.l.l.v).add T4_8.l.r.v).add T5_11.l.r.v) T1_11.l.r T2_8.l.l T3_3.l.l T4_8.l.r T5_11.l.r suffix8139 = some suffix8140 := by decide +kernel

private theorem ok_root_3_8_11_b0_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.l.l.v).add T3_3.l.r.v).add T4_8.l.l.v).add T5_11.l.l.v) T1_11.l.r T2_8.l.l T3_3.l.r T4_8.l.l T5_11.l.l suffix8140 = some suffix8173 := by decide +kernel

private theorem ok_root_3_8_11_b0_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.l.l.v).add T3_3.l.r.v).add T4_8.l.l.v).add T5_11.l.r.v) T1_11.l.r T2_8.l.l T3_3.l.r T4_8.l.l T5_11.l.r suffix8173 = some suffix8174 := by decide +kernel

private theorem ok_root_3_8_11_b0_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.l.l.v).add T3_3.l.r.v).add T4_8.l.r.v).add T5_11.l.l.v) T1_11.l.r T2_8.l.l T3_3.l.r T4_8.l.r T5_11.l.l suffix8174 = some suffix8207 := by decide +kernel

private theorem ok_root_3_8_11_b0_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.l.l.v).add T3_3.l.r.v).add T4_8.l.r.v).add T5_11.l.r.v) T1_11.l.r T2_8.l.l T3_3.l.r T4_8.l.r T5_11.l.r suffix8207 = some suffix8208 := by decide +kernel

private theorem ok_root_3_8_11_b0_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.l.r.v).add T3_3.l.l.v).add T4_8.l.l.v).add T5_11.l.l.v) T1_11.l.r T2_8.l.r T3_3.l.l T4_8.l.l T5_11.l.l suffix8208 = some suffix8241 := by decide +kernel

private theorem ok_root_3_8_11_b0_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.l.r.v).add T3_3.l.l.v).add T4_8.l.l.v).add T5_11.l.r.v) T1_11.l.r T2_8.l.r T3_3.l.l T4_8.l.l T5_11.l.r suffix8241 = some suffix8242 := by decide +kernel

private theorem ok_root_3_8_11_b0_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.l.r.v).add T3_3.l.l.v).add T4_8.l.r.v).add T5_11.l.l.v) T1_11.l.r T2_8.l.r T3_3.l.l T4_8.l.r T5_11.l.l suffix8242 = some suffix8275 := by decide +kernel

private theorem ok_root_3_8_11_b0_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.l.r.v).add T3_3.l.l.v).add T4_8.l.r.v).add T5_11.l.r.v) T1_11.l.r T2_8.l.r T3_3.l.l T4_8.l.r T5_11.l.r suffix8275 = some suffix8276 := by decide +kernel

private theorem ok_root_3_8_11_b0_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.l.r.v).add T3_3.l.r.v).add T4_8.l.l.v).add T5_11.l.l.v) T1_11.l.r T2_8.l.r T3_3.l.r T4_8.l.l T5_11.l.l suffix8276 = some suffix8309 := by decide +kernel

private theorem ok_root_3_8_11_b0_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.l.r.v).add T3_3.l.r.v).add T4_8.l.l.v).add T5_11.l.r.v) T1_11.l.r T2_8.l.r T3_3.l.r T4_8.l.l T5_11.l.r suffix8309 = some suffix8310 := by decide +kernel

private theorem ok_root_3_8_11_b0_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.l.r.v).add T3_3.l.r.v).add T4_8.l.r.v).add T5_11.l.l.v) T1_11.l.r T2_8.l.r T3_3.l.r T4_8.l.r T5_11.l.l suffix8310 = some suffix8343 := by decide +kernel

private theorem ok_root_3_8_11_b0_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.l.r.v).add T3_3.l.r.v).add T4_8.l.r.v).add T5_11.l.r.v) T1_11.l.r T2_8.l.r T3_3.l.r T4_8.l.r T5_11.l.r suffix8343 = some suffix8376 := by decide +kernel

private theorem ok_root_3_8_11_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_8.l.v).add T3_3.l.v).add T4_8.l.v).add T5_11.l.v) T1_11.l T2_8.l T3_3.l T4_8.l T5_11.l suffix7543 = some suffix8376 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_11.l T2_8.l T3_3.l T4_8.l T5_11.l suffix7544 = some suffix8376
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8072)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7808)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7676)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7610)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7577)
            · exact ok_root_3_8_11_b0_b0
            · exact ok_root_3_8_11_b0_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7643)
            · exact ok_root_3_8_11_b0_b2
            · exact ok_root_3_8_11_b0_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7742)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7709)
            · exact ok_root_3_8_11_b0_b4
            · exact ok_root_3_8_11_b0_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7775)
            · exact ok_root_3_8_11_b0_b6
            · exact ok_root_3_8_11_b0_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7940)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7874)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7841)
            · exact ok_root_3_8_11_b0_b8
            · exact ok_root_3_8_11_b0_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7907)
            · exact ok_root_3_8_11_b0_b10
            · exact ok_root_3_8_11_b0_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8006)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7973)
            · exact ok_root_3_8_11_b0_b12
            · exact ok_root_3_8_11_b0_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8039)
            · exact ok_root_3_8_11_b0_b14
            · exact ok_root_3_8_11_b0_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8208)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8140)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8106)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8105)
            · exact ok_root_3_8_11_b0_b16
            · exact ok_root_3_8_11_b0_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8139)
            · exact ok_root_3_8_11_b0_b18
            · exact ok_root_3_8_11_b0_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8174)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8173)
            · exact ok_root_3_8_11_b0_b20
            · exact ok_root_3_8_11_b0_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8207)
            · exact ok_root_3_8_11_b0_b22
            · exact ok_root_3_8_11_b0_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8276)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8242)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8241)
            · exact ok_root_3_8_11_b0_b24
            · exact ok_root_3_8_11_b0_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8275)
            · exact ok_root_3_8_11_b0_b26
            · exact ok_root_3_8_11_b0_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8310)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8309)
            · exact ok_root_3_8_11_b0_b28
            · exact ok_root_3_8_11_b0_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8343)
            · exact ok_root_3_8_11_b0_b30
            · exact ok_root_3_8_11_b0_b31

private theorem ok_root_3_8_11_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_8.l.v).add T3_3.l.v).add T4_8.l.v).add T5_11.r.v) T1_11.l T2_8.l T3_3.l T4_8.l T5_11.r suffix8376 = some suffix8472 := by decide +kernel

private theorem ok_root_3_8_11_b2_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.l.v).add T3_3.l.l.v).add T4_8.r.l.v).add T5_11.l.l.v) T1_11.l.l T2_8.l.l T3_3.l.l T4_8.r.l T5_11.l.l suffix8473 = some suffix8506 := by decide +kernel

private theorem ok_root_3_8_11_b2_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.l.v).add T3_3.l.l.v).add T4_8.r.l.v).add T5_11.l.r.v) T1_11.l.l T2_8.l.l T3_3.l.l T4_8.r.l T5_11.l.r suffix8506 = some suffix8539 := by decide +kernel

private theorem ok_root_3_8_11_b2_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.l.v).add T3_3.l.l.v).add T4_8.r.r.v).add T5_11.l.l.v) T1_11.l.l T2_8.l.l T3_3.l.l T4_8.r.r T5_11.l.l suffix8539 = some suffix8540 := by decide +kernel

private theorem ok_root_3_8_11_b2_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.l.v).add T3_3.l.l.v).add T4_8.r.r.v).add T5_11.l.r.v) T1_11.l.l T2_8.l.l T3_3.l.l T4_8.r.r T5_11.l.r suffix8540 = some suffix8541 := by decide +kernel

private theorem ok_root_3_8_11_b2_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.l.v).add T3_3.l.r.v).add T4_8.r.l.v).add T5_11.l.l.v) T1_11.l.l T2_8.l.l T3_3.l.r T4_8.r.l T5_11.l.l suffix8541 = some suffix8574 := by decide +kernel

private theorem ok_root_3_8_11_b2_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.l.v).add T3_3.l.r.v).add T4_8.r.l.v).add T5_11.l.r.v) T1_11.l.l T2_8.l.l T3_3.l.r T4_8.r.l T5_11.l.r suffix8574 = some suffix8607 := by decide +kernel

private theorem ok_root_3_8_11_b2_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.l.v).add T3_3.l.r.v).add T4_8.r.r.v).add T5_11.l.l.v) T1_11.l.l T2_8.l.l T3_3.l.r T4_8.r.r T5_11.l.l suffix8607 = some suffix8608 := by decide +kernel

private theorem ok_root_3_8_11_b2_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.l.v).add T3_3.l.r.v).add T4_8.r.r.v).add T5_11.l.r.v) T1_11.l.l T2_8.l.l T3_3.l.r T4_8.r.r T5_11.l.r suffix8608 = some suffix8634 := by decide +kernel

private theorem ok_root_3_8_11_b2_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.r.v).add T3_3.l.l.v).add T4_8.r.l.v).add T5_11.l.l.v) T1_11.l.l T2_8.l.r T3_3.l.l T4_8.r.l T5_11.l.l suffix8634 = some suffix8663 := by decide +kernel

private theorem ok_root_3_8_11_b2_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.r.v).add T3_3.l.l.v).add T4_8.r.l.v).add T5_11.l.r.v) T1_11.l.l T2_8.l.r T3_3.l.l T4_8.r.l T5_11.l.r suffix8663 = some suffix8693 := by decide +kernel

private theorem ok_root_3_8_11_b2_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.r.v).add T3_3.l.l.v).add T4_8.r.r.v).add T5_11.l.l.v) T1_11.l.l T2_8.l.r T3_3.l.l T4_8.r.r T5_11.l.l suffix8693 = some suffix8694 := by decide +kernel

private theorem ok_root_3_8_11_b2_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.r.v).add T3_3.l.l.v).add T4_8.r.r.v).add T5_11.l.r.v) T1_11.l.l T2_8.l.r T3_3.l.l T4_8.r.r T5_11.l.r suffix8694 = some suffix8695 := by decide +kernel

private theorem ok_root_3_8_11_b2_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.r.v).add T3_3.l.r.v).add T4_8.r.l.v).add T5_11.l.l.v) T1_11.l.l T2_8.l.r T3_3.l.r T4_8.r.l T5_11.l.l suffix8695 = some suffix8728 := by decide +kernel

private theorem ok_root_3_8_11_b2_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.r.v).add T3_3.l.r.v).add T4_8.r.l.v).add T5_11.l.r.v) T1_11.l.l T2_8.l.r T3_3.l.r T4_8.r.l T5_11.l.r suffix8728 = some suffix8761 := by decide +kernel

private theorem ok_root_3_8_11_b2_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.r.v).add T3_3.l.r.v).add T4_8.r.r.v).add T5_11.l.l.v) T1_11.l.l T2_8.l.r T3_3.l.r T4_8.r.r T5_11.l.l suffix8761 = some suffix8780 := by decide +kernel

private theorem ok_root_3_8_11_b2_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.r.v).add T3_3.l.r.v).add T4_8.r.r.v).add T5_11.l.r.v) T1_11.l.l T2_8.l.r T3_3.l.r T4_8.r.r T5_11.l.r suffix8780 = some suffix8807 := by decide +kernel

private theorem ok_root_3_8_11_b2_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.l.l.v).add T3_3.l.l.v).add T4_8.r.l.v).add T5_11.l.l.v) T1_11.l.r T2_8.l.l T3_3.l.l T4_8.r.l T5_11.l.l suffix8807 = some suffix8808 := by decide +kernel

private theorem ok_root_3_8_11_b2_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.l.l.v).add T3_3.l.l.v).add T4_8.r.l.v).add T5_11.l.r.v) T1_11.l.r T2_8.l.l T3_3.l.l T4_8.r.l T5_11.l.r suffix8808 = some suffix8809 := by decide +kernel

private theorem ok_root_3_8_11_b2_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.l.l.v).add T3_3.l.l.v).add T4_8.r.r.v).add T5_11.l.l.v) T1_11.l.r T2_8.l.l T3_3.l.l T4_8.r.r T5_11.l.l suffix8809 = some suffix8810 := by decide +kernel

private theorem ok_root_3_8_11_b2_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.l.l.v).add T3_3.l.l.v).add T4_8.r.r.v).add T5_11.l.r.v) T1_11.l.r T2_8.l.l T3_3.l.l T4_8.r.r T5_11.l.r suffix8810 = some suffix8811 := by decide +kernel

private theorem ok_root_3_8_11_b2_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.l.l.v).add T3_3.l.r.v).add T4_8.r.l.v).add T5_11.l.l.v) T1_11.l.r T2_8.l.l T3_3.l.r T4_8.r.l T5_11.l.l suffix8811 = some suffix8812 := by decide +kernel

private theorem ok_root_3_8_11_b2_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.l.l.v).add T3_3.l.r.v).add T4_8.r.l.v).add T5_11.l.r.v) T1_11.l.r T2_8.l.l T3_3.l.r T4_8.r.l T5_11.l.r suffix8812 = some suffix8813 := by decide +kernel

private theorem ok_root_3_8_11_b2_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.l.l.v).add T3_3.l.r.v).add T4_8.r.r.v).add T5_11.l.l.v) T1_11.l.r T2_8.l.l T3_3.l.r T4_8.r.r T5_11.l.l suffix8813 = some suffix8814 := by decide +kernel

private theorem ok_root_3_8_11_b2_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.l.l.v).add T3_3.l.r.v).add T4_8.r.r.v).add T5_11.l.r.v) T1_11.l.r T2_8.l.l T3_3.l.r T4_8.r.r T5_11.l.r suffix8814 = some suffix8815 := by decide +kernel

private theorem ok_root_3_8_11_b2_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.l.r.v).add T3_3.l.l.v).add T4_8.r.l.v).add T5_11.l.l.v) T1_11.l.r T2_8.l.r T3_3.l.l T4_8.r.l T5_11.l.l suffix8815 = some suffix8816 := by decide +kernel

private theorem ok_root_3_8_11_b2_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.l.r.v).add T3_3.l.l.v).add T4_8.r.l.v).add T5_11.l.r.v) T1_11.l.r T2_8.l.r T3_3.l.l T4_8.r.l T5_11.l.r suffix8816 = some suffix8817 := by decide +kernel

private theorem ok_root_3_8_11_b2_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.l.r.v).add T3_3.l.l.v).add T4_8.r.r.v).add T5_11.l.l.v) T1_11.l.r T2_8.l.r T3_3.l.l T4_8.r.r T5_11.l.l suffix8817 = some suffix8818 := by decide +kernel

private theorem ok_root_3_8_11_b2_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.l.r.v).add T3_3.l.l.v).add T4_8.r.r.v).add T5_11.l.r.v) T1_11.l.r T2_8.l.r T3_3.l.l T4_8.r.r T5_11.l.r suffix8818 = some suffix8819 := by decide +kernel

private theorem ok_root_3_8_11_b2_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.l.r.v).add T3_3.l.r.v).add T4_8.r.l.v).add T5_11.l.l.v) T1_11.l.r T2_8.l.r T3_3.l.r T4_8.r.l T5_11.l.l suffix8819 = some suffix8852 := by decide +kernel

private theorem ok_root_3_8_11_b2_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.l.r.v).add T3_3.l.r.v).add T4_8.r.l.v).add T5_11.l.r.v) T1_11.l.r T2_8.l.r T3_3.l.r T4_8.r.l T5_11.l.r suffix8852 = some suffix8885 := by decide +kernel

private theorem ok_root_3_8_11_b2_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.l.r.v).add T3_3.l.r.v).add T4_8.r.r.v).add T5_11.l.l.v) T1_11.l.r T2_8.l.r T3_3.l.r T4_8.r.r T5_11.l.l suffix8885 = some suffix8886 := by decide +kernel

private theorem ok_root_3_8_11_b2_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.l.r.v).add T3_3.l.r.v).add T4_8.r.r.v).add T5_11.l.r.v) T1_11.l.r T2_8.l.r T3_3.l.r T4_8.r.r T5_11.l.r suffix8886 = some suffix8887 := by decide +kernel

private theorem ok_root_3_8_11_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_8.l.v).add T3_3.l.v).add T4_8.r.v).add T5_11.l.v) T1_11.l T2_8.l T3_3.l T4_8.r T5_11.l suffix8472 = some suffix8887 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_11.l T2_8.l T3_3.l T4_8.r T5_11.l suffix8473 = some suffix8887
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8807)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8634)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8541)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8539)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8506)
            · exact ok_root_3_8_11_b2_b0
            · exact ok_root_3_8_11_b2_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8540)
            · exact ok_root_3_8_11_b2_b2
            · exact ok_root_3_8_11_b2_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8607)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8574)
            · exact ok_root_3_8_11_b2_b4
            · exact ok_root_3_8_11_b2_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8608)
            · exact ok_root_3_8_11_b2_b6
            · exact ok_root_3_8_11_b2_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8695)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8693)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8663)
            · exact ok_root_3_8_11_b2_b8
            · exact ok_root_3_8_11_b2_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8694)
            · exact ok_root_3_8_11_b2_b10
            · exact ok_root_3_8_11_b2_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8761)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8728)
            · exact ok_root_3_8_11_b2_b12
            · exact ok_root_3_8_11_b2_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8780)
            · exact ok_root_3_8_11_b2_b14
            · exact ok_root_3_8_11_b2_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8815)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8811)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8809)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8808)
            · exact ok_root_3_8_11_b2_b16
            · exact ok_root_3_8_11_b2_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8810)
            · exact ok_root_3_8_11_b2_b18
            · exact ok_root_3_8_11_b2_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8813)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8812)
            · exact ok_root_3_8_11_b2_b20
            · exact ok_root_3_8_11_b2_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8814)
            · exact ok_root_3_8_11_b2_b22
            · exact ok_root_3_8_11_b2_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8819)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8817)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8816)
            · exact ok_root_3_8_11_b2_b24
            · exact ok_root_3_8_11_b2_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8818)
            · exact ok_root_3_8_11_b2_b26
            · exact ok_root_3_8_11_b2_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8885)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8852)
            · exact ok_root_3_8_11_b2_b28
            · exact ok_root_3_8_11_b2_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8886)
            · exact ok_root_3_8_11_b2_b30
            · exact ok_root_3_8_11_b2_b31

private theorem ok_root_3_8_11_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_8.l.v).add T3_3.l.v).add T4_8.r.v).add T5_11.r.v) T1_11.l T2_8.l T3_3.l T4_8.r T5_11.r suffix8887 = some suffix9024 := by decide +kernel

private theorem ok_root_3_8_11_b4_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.l.v).add T3_3.r.l.v).add T4_8.l.l.v).add T5_11.l.l.v) T1_11.l.l T2_8.l.l T3_3.r.l T4_8.l.l T5_11.l.l suffix9025 = some suffix9058 := by decide +kernel

private theorem ok_root_3_8_11_b4_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.l.v).add T3_3.r.l.v).add T4_8.l.l.v).add T5_11.l.r.v) T1_11.l.l T2_8.l.l T3_3.r.l T4_8.l.l T5_11.l.r suffix9058 = some suffix9084 := by decide +kernel

private theorem ok_root_3_8_11_b4_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.l.v).add T3_3.r.l.v).add T4_8.l.r.v).add T5_11.l.l.v) T1_11.l.l T2_8.l.l T3_3.r.l T4_8.l.r T5_11.l.l suffix9084 = some suffix9117 := by decide +kernel

private theorem ok_root_3_8_11_b4_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.l.v).add T3_3.r.l.v).add T4_8.l.r.v).add T5_11.l.r.v) T1_11.l.l T2_8.l.l T3_3.r.l T4_8.l.r T5_11.l.r suffix9117 = some suffix9150 := by decide +kernel

private theorem ok_root_3_8_11_b4_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.l.v).add T3_3.r.r.v).add T4_8.l.l.v).add T5_11.l.l.v) T1_11.l.l T2_8.l.l T3_3.r.r T4_8.l.l T5_11.l.l suffix9150 = some suffix9151 := by decide +kernel

private theorem ok_root_3_8_11_b4_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.l.v).add T3_3.r.r.v).add T4_8.l.l.v).add T5_11.l.r.v) T1_11.l.l T2_8.l.l T3_3.r.r T4_8.l.l T5_11.l.r suffix9151 = some suffix9152 := by decide +kernel

private theorem ok_root_3_8_11_b4_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.l.v).add T3_3.r.r.v).add T4_8.l.r.v).add T5_11.l.l.v) T1_11.l.l T2_8.l.l T3_3.r.r T4_8.l.r T5_11.l.l suffix9152 = some suffix9153 := by decide +kernel

private theorem ok_root_3_8_11_b4_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.l.v).add T3_3.r.r.v).add T4_8.l.r.v).add T5_11.l.r.v) T1_11.l.l T2_8.l.l T3_3.r.r T4_8.l.r T5_11.l.r suffix9153 = some suffix9154 := by decide +kernel

private theorem ok_root_3_8_11_b4_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.r.v).add T3_3.r.l.v).add T4_8.l.l.v).add T5_11.l.l.v) T1_11.l.l T2_8.l.r T3_3.r.l T4_8.l.l T5_11.l.l suffix9154 = some suffix9187 := by decide +kernel

private theorem ok_root_3_8_11_b4_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.r.v).add T3_3.r.l.v).add T4_8.l.l.v).add T5_11.l.r.v) T1_11.l.l T2_8.l.r T3_3.r.l T4_8.l.l T5_11.l.r suffix9187 = some suffix9217 := by decide +kernel

private theorem ok_root_3_8_11_b4_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.r.v).add T3_3.r.l.v).add T4_8.l.r.v).add T5_11.l.l.v) T1_11.l.l T2_8.l.r T3_3.r.l T4_8.l.r T5_11.l.l suffix9217 = some suffix9250 := by decide +kernel

private theorem ok_root_3_8_11_b4_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.r.v).add T3_3.r.l.v).add T4_8.l.r.v).add T5_11.l.r.v) T1_11.l.l T2_8.l.r T3_3.r.l T4_8.l.r T5_11.l.r suffix9250 = some suffix9283 := by decide +kernel

private theorem ok_root_3_8_11_b4_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.r.v).add T3_3.r.r.v).add T4_8.l.l.v).add T5_11.l.l.v) T1_11.l.l T2_8.l.r T3_3.r.r T4_8.l.l T5_11.l.l suffix9283 = some suffix9284 := by decide +kernel

private theorem ok_root_3_8_11_b4_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.r.v).add T3_3.r.r.v).add T4_8.l.l.v).add T5_11.l.r.v) T1_11.l.l T2_8.l.r T3_3.r.r T4_8.l.l T5_11.l.r suffix9284 = some suffix9285 := by decide +kernel

private theorem ok_root_3_8_11_b4_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.r.v).add T3_3.r.r.v).add T4_8.l.r.v).add T5_11.l.l.v) T1_11.l.l T2_8.l.r T3_3.r.r T4_8.l.r T5_11.l.l suffix9285 = some suffix9317 := by decide +kernel

private theorem ok_root_3_8_11_b4_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.r.v).add T3_3.r.r.v).add T4_8.l.r.v).add T5_11.l.r.v) T1_11.l.l T2_8.l.r T3_3.r.r T4_8.l.r T5_11.l.r suffix9317 = some suffix9344 := by decide +kernel

private theorem ok_root_3_8_11_b4_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.l.l.v).add T3_3.r.l.v).add T4_8.l.l.v).add T5_11.l.l.v) T1_11.l.r T2_8.l.l T3_3.r.l T4_8.l.l T5_11.l.l suffix9344 = some suffix9370 := by decide +kernel

private theorem ok_root_3_8_11_b4_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.l.l.v).add T3_3.r.l.v).add T4_8.l.l.v).add T5_11.l.r.v) T1_11.l.r T2_8.l.l T3_3.r.l T4_8.l.l T5_11.l.r suffix9370 = some suffix9371 := by decide +kernel

private theorem ok_root_3_8_11_b4_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.l.l.v).add T3_3.r.l.v).add T4_8.l.r.v).add T5_11.l.l.v) T1_11.l.r T2_8.l.l T3_3.r.l T4_8.l.r T5_11.l.l suffix9371 = some suffix9401 := by decide +kernel

private theorem ok_root_3_8_11_b4_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.l.l.v).add T3_3.r.l.v).add T4_8.l.r.v).add T5_11.l.r.v) T1_11.l.r T2_8.l.l T3_3.r.l T4_8.l.r T5_11.l.r suffix9401 = some suffix9402 := by decide +kernel

private theorem ok_root_3_8_11_b4_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.l.l.v).add T3_3.r.r.v).add T4_8.l.l.v).add T5_11.l.l.v) T1_11.l.r T2_8.l.l T3_3.r.r T4_8.l.l T5_11.l.l suffix9402 = some suffix9403 := by decide +kernel

private theorem ok_root_3_8_11_b4_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.l.l.v).add T3_3.r.r.v).add T4_8.l.l.v).add T5_11.l.r.v) T1_11.l.r T2_8.l.l T3_3.r.r T4_8.l.l T5_11.l.r suffix9403 = some suffix9404 := by decide +kernel

private theorem ok_root_3_8_11_b4_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.l.l.v).add T3_3.r.r.v).add T4_8.l.r.v).add T5_11.l.l.v) T1_11.l.r T2_8.l.l T3_3.r.r T4_8.l.r T5_11.l.l suffix9404 = some suffix9405 := by decide +kernel

private theorem ok_root_3_8_11_b4_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.l.l.v).add T3_3.r.r.v).add T4_8.l.r.v).add T5_11.l.r.v) T1_11.l.r T2_8.l.l T3_3.r.r T4_8.l.r T5_11.l.r suffix9405 = some suffix9406 := by decide +kernel

private theorem ok_root_3_8_11_b4_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.l.r.v).add T3_3.r.l.v).add T4_8.l.l.v).add T5_11.l.l.v) T1_11.l.r T2_8.l.r T3_3.r.l T4_8.l.l T5_11.l.l suffix9406 = some suffix9439 := by decide +kernel

private theorem ok_root_3_8_11_b4_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.l.r.v).add T3_3.r.l.v).add T4_8.l.l.v).add T5_11.l.r.v) T1_11.l.r T2_8.l.r T3_3.r.l T4_8.l.l T5_11.l.r suffix9439 = some suffix9440 := by decide +kernel

private theorem ok_root_3_8_11_b4_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.l.r.v).add T3_3.r.l.v).add T4_8.l.r.v).add T5_11.l.l.v) T1_11.l.r T2_8.l.r T3_3.r.l T4_8.l.r T5_11.l.l suffix9440 = some suffix9473 := by decide +kernel

private theorem ok_root_3_8_11_b4_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.l.r.v).add T3_3.r.l.v).add T4_8.l.r.v).add T5_11.l.r.v) T1_11.l.r T2_8.l.r T3_3.r.l T4_8.l.r T5_11.l.r suffix9473 = some suffix9506 := by decide +kernel

private theorem ok_root_3_8_11_b4_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.l.r.v).add T3_3.r.r.v).add T4_8.l.l.v).add T5_11.l.l.v) T1_11.l.r T2_8.l.r T3_3.r.r T4_8.l.l T5_11.l.l suffix9506 = some suffix9507 := by decide +kernel

private theorem ok_root_3_8_11_b4_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.l.r.v).add T3_3.r.r.v).add T4_8.l.l.v).add T5_11.l.r.v) T1_11.l.r T2_8.l.r T3_3.r.r T4_8.l.l T5_11.l.r suffix9507 = some suffix9508 := by decide +kernel

private theorem ok_root_3_8_11_b4_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.l.r.v).add T3_3.r.r.v).add T4_8.l.r.v).add T5_11.l.l.v) T1_11.l.r T2_8.l.r T3_3.r.r T4_8.l.r T5_11.l.l suffix9508 = some suffix9535 := by decide +kernel

private theorem ok_root_3_8_11_b4_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.l.r.v).add T3_3.r.r.v).add T4_8.l.r.v).add T5_11.l.r.v) T1_11.l.r T2_8.l.r T3_3.r.r T4_8.l.r T5_11.l.r suffix9535 = some suffix9536 := by decide +kernel

private theorem ok_root_3_8_11_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_8.l.v).add T3_3.r.v).add T4_8.l.v).add T5_11.l.v) T1_11.l T2_8.l T3_3.r T4_8.l T5_11.l suffix9024 = some suffix9536 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_11.l T2_8.l T3_3.r T4_8.l T5_11.l suffix9025 = some suffix9536
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9344)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9154)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9150)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9084)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9058)
            · exact ok_root_3_8_11_b4_b0
            · exact ok_root_3_8_11_b4_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9117)
            · exact ok_root_3_8_11_b4_b2
            · exact ok_root_3_8_11_b4_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9152)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9151)
            · exact ok_root_3_8_11_b4_b4
            · exact ok_root_3_8_11_b4_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9153)
            · exact ok_root_3_8_11_b4_b6
            · exact ok_root_3_8_11_b4_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9283)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9217)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9187)
            · exact ok_root_3_8_11_b4_b8
            · exact ok_root_3_8_11_b4_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9250)
            · exact ok_root_3_8_11_b4_b10
            · exact ok_root_3_8_11_b4_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9285)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9284)
            · exact ok_root_3_8_11_b4_b12
            · exact ok_root_3_8_11_b4_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9317)
            · exact ok_root_3_8_11_b4_b14
            · exact ok_root_3_8_11_b4_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9406)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9402)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9371)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9370)
            · exact ok_root_3_8_11_b4_b16
            · exact ok_root_3_8_11_b4_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9401)
            · exact ok_root_3_8_11_b4_b18
            · exact ok_root_3_8_11_b4_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9404)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9403)
            · exact ok_root_3_8_11_b4_b20
            · exact ok_root_3_8_11_b4_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9405)
            · exact ok_root_3_8_11_b4_b22
            · exact ok_root_3_8_11_b4_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9506)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9440)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9439)
            · exact ok_root_3_8_11_b4_b24
            · exact ok_root_3_8_11_b4_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9473)
            · exact ok_root_3_8_11_b4_b26
            · exact ok_root_3_8_11_b4_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9508)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9507)
            · exact ok_root_3_8_11_b4_b28
            · exact ok_root_3_8_11_b4_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9535)
            · exact ok_root_3_8_11_b4_b30
            · exact ok_root_3_8_11_b4_b31

private theorem ok_root_3_8_11_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_8.l.v).add T3_3.r.v).add T4_8.l.v).add T5_11.r.v) T1_11.l T2_8.l T3_3.r T4_8.l T5_11.r suffix9536 = some suffix9553 := by decide +kernel

private theorem ok_root_3_8_11_b6_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.l.v).add T3_3.r.l.v).add T4_8.r.l.v).add T5_11.l.l.v) T1_11.l.l T2_8.l.l T3_3.r.l T4_8.r.l T5_11.l.l suffix9554 = some suffix9587 := by decide +kernel

private theorem ok_root_3_8_11_b6_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.l.v).add T3_3.r.l.v).add T4_8.r.l.v).add T5_11.l.r.v) T1_11.l.l T2_8.l.l T3_3.r.l T4_8.r.l T5_11.l.r suffix9587 = some suffix9620 := by decide +kernel

private theorem ok_root_3_8_11_b6_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.l.v).add T3_3.r.l.v).add T4_8.r.r.v).add T5_11.l.l.v) T1_11.l.l T2_8.l.l T3_3.r.l T4_8.r.r T5_11.l.l suffix9620 = some suffix9621 := by decide +kernel

private theorem ok_root_3_8_11_b6_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.l.v).add T3_3.r.l.v).add T4_8.r.r.v).add T5_11.l.r.v) T1_11.l.l T2_8.l.l T3_3.r.l T4_8.r.r T5_11.l.r suffix9621 = some suffix9641 := by decide +kernel

private theorem ok_root_3_8_11_b6_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.l.v).add T3_3.r.r.v).add T4_8.r.l.v).add T5_11.l.l.v) T1_11.l.l T2_8.l.l T3_3.r.r T4_8.r.l T5_11.l.l suffix9641 = some suffix9642 := by decide +kernel

private theorem ok_root_3_8_11_b6_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.l.v).add T3_3.r.r.v).add T4_8.r.l.v).add T5_11.l.r.v) T1_11.l.l T2_8.l.l T3_3.r.r T4_8.r.l T5_11.l.r suffix9642 = some suffix9643 := by decide +kernel

private theorem ok_root_3_8_11_b6_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.l.v).add T3_3.r.r.v).add T4_8.r.r.v).add T5_11.l.l.v) T1_11.l.l T2_8.l.l T3_3.r.r T4_8.r.r T5_11.l.l suffix9643 = some suffix9644 := by decide +kernel

private theorem ok_root_3_8_11_b6_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.l.v).add T3_3.r.r.v).add T4_8.r.r.v).add T5_11.l.r.v) T1_11.l.l T2_8.l.l T3_3.r.r T4_8.r.r T5_11.l.r suffix9644 = some suffix9645 := by decide +kernel

private theorem ok_root_3_8_11_b6_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.r.v).add T3_3.r.l.v).add T4_8.r.l.v).add T5_11.l.l.v) T1_11.l.l T2_8.l.r T3_3.r.l T4_8.r.l T5_11.l.l suffix9645 = some suffix9678 := by decide +kernel

private theorem ok_root_3_8_11_b6_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.r.v).add T3_3.r.l.v).add T4_8.r.l.v).add T5_11.l.r.v) T1_11.l.l T2_8.l.r T3_3.r.l T4_8.r.l T5_11.l.r suffix9678 = some suffix9711 := by decide +kernel

private theorem ok_root_3_8_11_b6_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.r.v).add T3_3.r.l.v).add T4_8.r.r.v).add T5_11.l.l.v) T1_11.l.l T2_8.l.r T3_3.r.l T4_8.r.r T5_11.l.l suffix9711 = some suffix9712 := by decide +kernel

private theorem ok_root_3_8_11_b6_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.r.v).add T3_3.r.l.v).add T4_8.r.r.v).add T5_11.l.r.v) T1_11.l.l T2_8.l.r T3_3.r.l T4_8.r.r T5_11.l.r suffix9712 = some suffix9745 := by decide +kernel

private theorem ok_root_3_8_11_b6_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.r.v).add T3_3.r.r.v).add T4_8.r.l.v).add T5_11.l.l.v) T1_11.l.l T2_8.l.r T3_3.r.r T4_8.r.l T5_11.l.l suffix9745 = some suffix9776 := by decide +kernel

private theorem ok_root_3_8_11_b6_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.r.v).add T3_3.r.r.v).add T4_8.r.l.v).add T5_11.l.r.v) T1_11.l.l T2_8.l.r T3_3.r.r T4_8.r.l T5_11.l.r suffix9776 = some suffix9809 := by decide +kernel

private theorem ok_root_3_8_11_b6_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.r.v).add T3_3.r.r.v).add T4_8.r.r.v).add T5_11.l.l.v) T1_11.l.l T2_8.l.r T3_3.r.r T4_8.r.r T5_11.l.l suffix9809 = some suffix9810 := by decide +kernel

private theorem ok_root_3_8_11_b6_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.r.v).add T3_3.r.r.v).add T4_8.r.r.v).add T5_11.l.r.v) T1_11.l.l T2_8.l.r T3_3.r.r T4_8.r.r T5_11.l.r suffix9810 = some suffix9838 := by decide +kernel

private theorem ok_root_3_8_11_b6_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.l.l.v).add T3_3.r.l.v).add T4_8.r.l.v).add T5_11.l.l.v) T1_11.l.r T2_8.l.l T3_3.r.l T4_8.r.l T5_11.l.l suffix9838 = some suffix9839 := by decide +kernel

private theorem ok_root_3_8_11_b6_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.l.l.v).add T3_3.r.l.v).add T4_8.r.l.v).add T5_11.l.r.v) T1_11.l.r T2_8.l.l T3_3.r.l T4_8.r.l T5_11.l.r suffix9839 = some suffix9840 := by decide +kernel

private theorem ok_root_3_8_11_b6_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.l.l.v).add T3_3.r.l.v).add T4_8.r.r.v).add T5_11.l.l.v) T1_11.l.r T2_8.l.l T3_3.r.l T4_8.r.r T5_11.l.l suffix9840 = some suffix9841 := by decide +kernel

private theorem ok_root_3_8_11_b6_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.l.l.v).add T3_3.r.l.v).add T4_8.r.r.v).add T5_11.l.r.v) T1_11.l.r T2_8.l.l T3_3.r.l T4_8.r.r T5_11.l.r suffix9841 = some suffix9842 := by decide +kernel

private theorem ok_root_3_8_11_b6_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.l.l.v).add T3_3.r.r.v).add T4_8.r.l.v).add T5_11.l.l.v) T1_11.l.r T2_8.l.l T3_3.r.r T4_8.r.l T5_11.l.l suffix9842 = some suffix9843 := by decide +kernel

private theorem ok_root_3_8_11_b6_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.l.l.v).add T3_3.r.r.v).add T4_8.r.l.v).add T5_11.l.r.v) T1_11.l.r T2_8.l.l T3_3.r.r T4_8.r.l T5_11.l.r suffix9843 = some suffix9844 := by decide +kernel

private theorem ok_root_3_8_11_b6_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.l.l.v).add T3_3.r.r.v).add T4_8.r.r.v).add T5_11.l.l.v) T1_11.l.r T2_8.l.l T3_3.r.r T4_8.r.r T5_11.l.l suffix9844 = some suffix9845 := by decide +kernel

private theorem ok_root_3_8_11_b6_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.l.l.v).add T3_3.r.r.v).add T4_8.r.r.v).add T5_11.l.r.v) T1_11.l.r T2_8.l.l T3_3.r.r T4_8.r.r T5_11.l.r suffix9845 = some suffix9846 := by decide +kernel

private theorem ok_root_3_8_11_b6_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.l.r.v).add T3_3.r.l.v).add T4_8.r.l.v).add T5_11.l.l.v) T1_11.l.r T2_8.l.r T3_3.r.l T4_8.r.l T5_11.l.l suffix9846 = some suffix9879 := by decide +kernel

private theorem ok_root_3_8_11_b6_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.l.r.v).add T3_3.r.l.v).add T4_8.r.l.v).add T5_11.l.r.v) T1_11.l.r T2_8.l.r T3_3.r.l T4_8.r.l T5_11.l.r suffix9879 = some suffix9912 := by decide +kernel

private theorem ok_root_3_8_11_b6_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.l.r.v).add T3_3.r.l.v).add T4_8.r.r.v).add T5_11.l.l.v) T1_11.l.r T2_8.l.r T3_3.r.l T4_8.r.r T5_11.l.l suffix9912 = some suffix9913 := by decide +kernel

private theorem ok_root_3_8_11_b6_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.l.r.v).add T3_3.r.l.v).add T4_8.r.r.v).add T5_11.l.r.v) T1_11.l.r T2_8.l.r T3_3.r.l T4_8.r.r T5_11.l.r suffix9913 = some suffix9914 := by decide +kernel

private theorem ok_root_3_8_11_b6_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.l.r.v).add T3_3.r.r.v).add T4_8.r.l.v).add T5_11.l.l.v) T1_11.l.r T2_8.l.r T3_3.r.r T4_8.r.l T5_11.l.l suffix9914 = some suffix9940 := by decide +kernel

private theorem ok_root_3_8_11_b6_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.l.r.v).add T3_3.r.r.v).add T4_8.r.l.v).add T5_11.l.r.v) T1_11.l.r T2_8.l.r T3_3.r.r T4_8.r.l T5_11.l.r suffix9940 = some suffix9941 := by decide +kernel

private theorem ok_root_3_8_11_b6_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.l.r.v).add T3_3.r.r.v).add T4_8.r.r.v).add T5_11.l.l.v) T1_11.l.r T2_8.l.r T3_3.r.r T4_8.r.r T5_11.l.l suffix9941 = some suffix9942 := by decide +kernel

private theorem ok_root_3_8_11_b6_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.l.r.v).add T3_3.r.r.v).add T4_8.r.r.v).add T5_11.l.r.v) T1_11.l.r T2_8.l.r T3_3.r.r T4_8.r.r T5_11.l.r suffix9942 = some suffix9943 := by decide +kernel

private theorem ok_root_3_8_11_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_8.l.v).add T3_3.r.v).add T4_8.r.v).add T5_11.l.v) T1_11.l T2_8.l T3_3.r T4_8.r T5_11.l suffix9553 = some suffix9943 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_11.l T2_8.l T3_3.r T4_8.r T5_11.l suffix9554 = some suffix9943
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9838)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9645)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9641)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9620)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9587)
            · exact ok_root_3_8_11_b6_b0
            · exact ok_root_3_8_11_b6_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9621)
            · exact ok_root_3_8_11_b6_b2
            · exact ok_root_3_8_11_b6_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9643)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9642)
            · exact ok_root_3_8_11_b6_b4
            · exact ok_root_3_8_11_b6_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9644)
            · exact ok_root_3_8_11_b6_b6
            · exact ok_root_3_8_11_b6_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9745)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9711)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9678)
            · exact ok_root_3_8_11_b6_b8
            · exact ok_root_3_8_11_b6_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9712)
            · exact ok_root_3_8_11_b6_b10
            · exact ok_root_3_8_11_b6_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9809)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9776)
            · exact ok_root_3_8_11_b6_b12
            · exact ok_root_3_8_11_b6_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9810)
            · exact ok_root_3_8_11_b6_b14
            · exact ok_root_3_8_11_b6_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9846)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9842)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9840)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9839)
            · exact ok_root_3_8_11_b6_b16
            · exact ok_root_3_8_11_b6_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9841)
            · exact ok_root_3_8_11_b6_b18
            · exact ok_root_3_8_11_b6_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9844)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9843)
            · exact ok_root_3_8_11_b6_b20
            · exact ok_root_3_8_11_b6_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9845)
            · exact ok_root_3_8_11_b6_b22
            · exact ok_root_3_8_11_b6_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9914)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9912)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9879)
            · exact ok_root_3_8_11_b6_b24
            · exact ok_root_3_8_11_b6_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9913)
            · exact ok_root_3_8_11_b6_b26
            · exact ok_root_3_8_11_b6_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9941)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9940)
            · exact ok_root_3_8_11_b6_b28
            · exact ok_root_3_8_11_b6_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9942)
            · exact ok_root_3_8_11_b6_b30
            · exact ok_root_3_8_11_b6_b31

private theorem ok_root_3_8_11_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_8.l.v).add T3_3.r.v).add T4_8.r.v).add T5_11.r.v) T1_11.l T2_8.l T3_3.r T4_8.r T5_11.r suffix9943 = some suffix10136 := by decide +kernel

private theorem ok_root_3_8_11_b8_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.r.l.v).add T3_3.l.l.v).add T4_8.l.l.v).add T5_11.l.l.v) T1_11.l.l T2_8.r.l T3_3.l.l T4_8.l.l T5_11.l.l suffix10137 = some suffix10170 := by decide +kernel

private theorem ok_root_3_8_11_b8_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.r.l.v).add T3_3.l.l.v).add T4_8.l.l.v).add T5_11.l.r.v) T1_11.l.l T2_8.r.l T3_3.l.l T4_8.l.l T5_11.l.r suffix10170 = some suffix10171 := by decide +kernel

private theorem ok_root_3_8_11_b8_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.r.l.v).add T3_3.l.l.v).add T4_8.l.r.v).add T5_11.l.l.v) T1_11.l.l T2_8.r.l T3_3.l.l T4_8.l.r T5_11.l.l suffix10171 = some suffix10200 := by decide +kernel

private theorem ok_root_3_8_11_b8_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.r.l.v).add T3_3.l.l.v).add T4_8.l.r.v).add T5_11.l.r.v) T1_11.l.l T2_8.r.l T3_3.l.l T4_8.l.r T5_11.l.r suffix10200 = some suffix10201 := by decide +kernel

private theorem ok_root_3_8_11_b8_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.r.l.v).add T3_3.l.r.v).add T4_8.l.l.v).add T5_11.l.l.v) T1_11.l.l T2_8.r.l T3_3.l.r T4_8.l.l T5_11.l.l suffix10201 = some suffix10234 := by decide +kernel

private theorem ok_root_3_8_11_b8_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.r.l.v).add T3_3.l.r.v).add T4_8.l.l.v).add T5_11.l.r.v) T1_11.l.l T2_8.r.l T3_3.l.r T4_8.l.l T5_11.l.r suffix10234 = some suffix10235 := by decide +kernel

private theorem ok_root_3_8_11_b8_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.r.l.v).add T3_3.l.r.v).add T4_8.l.r.v).add T5_11.l.l.v) T1_11.l.l T2_8.r.l T3_3.l.r T4_8.l.r T5_11.l.l suffix10235 = some suffix10268 := by decide +kernel

private theorem ok_root_3_8_11_b8_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.r.l.v).add T3_3.l.r.v).add T4_8.l.r.v).add T5_11.l.r.v) T1_11.l.l T2_8.r.l T3_3.l.r T4_8.l.r T5_11.l.r suffix10268 = some suffix10301 := by decide +kernel

private theorem ok_root_3_8_11_b8_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.r.r.v).add T3_3.l.l.v).add T4_8.l.l.v).add T5_11.l.l.v) T1_11.l.l T2_8.r.r T3_3.l.l T4_8.l.l T5_11.l.l suffix10301 = some suffix10302 := by decide +kernel

private theorem ok_root_3_8_11_b8_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.r.r.v).add T3_3.l.l.v).add T4_8.l.l.v).add T5_11.l.r.v) T1_11.l.l T2_8.r.r T3_3.l.l T4_8.l.l T5_11.l.r suffix10302 = some suffix10303 := by decide +kernel

private theorem ok_root_3_8_11_b8_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.r.r.v).add T3_3.l.l.v).add T4_8.l.r.v).add T5_11.l.l.v) T1_11.l.l T2_8.r.r T3_3.l.l T4_8.l.r T5_11.l.l suffix10303 = some suffix10304 := by decide +kernel

private theorem ok_root_3_8_11_b8_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.r.r.v).add T3_3.l.l.v).add T4_8.l.r.v).add T5_11.l.r.v) T1_11.l.l T2_8.r.r T3_3.l.l T4_8.l.r T5_11.l.r suffix10304 = some suffix10305 := by decide +kernel

private theorem ok_root_3_8_11_b8_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.r.r.v).add T3_3.l.r.v).add T4_8.l.l.v).add T5_11.l.l.v) T1_11.l.l T2_8.r.r T3_3.l.r T4_8.l.l T5_11.l.l suffix10305 = some suffix10306 := by decide +kernel

private theorem ok_root_3_8_11_b8_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.r.r.v).add T3_3.l.r.v).add T4_8.l.l.v).add T5_11.l.r.v) T1_11.l.l T2_8.r.r T3_3.l.r T4_8.l.l T5_11.l.r suffix10306 = some suffix10307 := by decide +kernel

private theorem ok_root_3_8_11_b8_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.r.r.v).add T3_3.l.r.v).add T4_8.l.r.v).add T5_11.l.l.v) T1_11.l.l T2_8.r.r T3_3.l.r T4_8.l.r T5_11.l.l suffix10307 = some suffix10326 := by decide +kernel

private theorem ok_root_3_8_11_b8_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.r.r.v).add T3_3.l.r.v).add T4_8.l.r.v).add T5_11.l.r.v) T1_11.l.l T2_8.r.r T3_3.l.r T4_8.l.r T5_11.l.r suffix10326 = some suffix10327 := by decide +kernel

private theorem ok_root_3_8_11_b8_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.r.l.v).add T3_3.l.l.v).add T4_8.l.l.v).add T5_11.l.l.v) T1_11.l.r T2_8.r.l T3_3.l.l T4_8.l.l T5_11.l.l suffix10327 = some suffix10360 := by decide +kernel

private theorem ok_root_3_8_11_b8_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.r.l.v).add T3_3.l.l.v).add T4_8.l.l.v).add T5_11.l.r.v) T1_11.l.r T2_8.r.l T3_3.l.l T4_8.l.l T5_11.l.r suffix10360 = some suffix10361 := by decide +kernel

private theorem ok_root_3_8_11_b8_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.r.l.v).add T3_3.l.l.v).add T4_8.l.r.v).add T5_11.l.l.v) T1_11.l.r T2_8.r.l T3_3.l.l T4_8.l.r T5_11.l.l suffix10361 = some suffix10391 := by decide +kernel

private theorem ok_root_3_8_11_b8_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.r.l.v).add T3_3.l.l.v).add T4_8.l.r.v).add T5_11.l.r.v) T1_11.l.r T2_8.r.l T3_3.l.l T4_8.l.r T5_11.l.r suffix10391 = some suffix10392 := by decide +kernel

private theorem ok_root_3_8_11_b8_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.r.l.v).add T3_3.l.r.v).add T4_8.l.l.v).add T5_11.l.l.v) T1_11.l.r T2_8.r.l T3_3.l.r T4_8.l.l T5_11.l.l suffix10392 = some suffix10425 := by decide +kernel

private theorem ok_root_3_8_11_b8_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.r.l.v).add T3_3.l.r.v).add T4_8.l.l.v).add T5_11.l.r.v) T1_11.l.r T2_8.r.l T3_3.l.r T4_8.l.l T5_11.l.r suffix10425 = some suffix10426 := by decide +kernel

private theorem ok_root_3_8_11_b8_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.r.l.v).add T3_3.l.r.v).add T4_8.l.r.v).add T5_11.l.l.v) T1_11.l.r T2_8.r.l T3_3.l.r T4_8.l.r T5_11.l.l suffix10426 = some suffix10459 := by decide +kernel

private theorem ok_root_3_8_11_b8_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.r.l.v).add T3_3.l.r.v).add T4_8.l.r.v).add T5_11.l.r.v) T1_11.l.r T2_8.r.l T3_3.l.r T4_8.l.r T5_11.l.r suffix10459 = some suffix10492 := by decide +kernel

private theorem ok_root_3_8_11_b8_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.r.r.v).add T3_3.l.l.v).add T4_8.l.l.v).add T5_11.l.l.v) T1_11.l.r T2_8.r.r T3_3.l.l T4_8.l.l T5_11.l.l suffix10492 = some suffix10493 := by decide +kernel

private theorem ok_root_3_8_11_b8_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.r.r.v).add T3_3.l.l.v).add T4_8.l.l.v).add T5_11.l.r.v) T1_11.l.r T2_8.r.r T3_3.l.l T4_8.l.l T5_11.l.r suffix10493 = some suffix10494 := by decide +kernel

private theorem ok_root_3_8_11_b8_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.r.r.v).add T3_3.l.l.v).add T4_8.l.r.v).add T5_11.l.l.v) T1_11.l.r T2_8.r.r T3_3.l.l T4_8.l.r T5_11.l.l suffix10494 = some suffix10495 := by decide +kernel

private theorem ok_root_3_8_11_b8_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.r.r.v).add T3_3.l.l.v).add T4_8.l.r.v).add T5_11.l.r.v) T1_11.l.r T2_8.r.r T3_3.l.l T4_8.l.r T5_11.l.r suffix10495 = some suffix10496 := by decide +kernel

private theorem ok_root_3_8_11_b8_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.r.r.v).add T3_3.l.r.v).add T4_8.l.l.v).add T5_11.l.l.v) T1_11.l.r T2_8.r.r T3_3.l.r T4_8.l.l T5_11.l.l suffix10496 = some suffix10522 := by decide +kernel

private theorem ok_root_3_8_11_b8_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.r.r.v).add T3_3.l.r.v).add T4_8.l.l.v).add T5_11.l.r.v) T1_11.l.r T2_8.r.r T3_3.l.r T4_8.l.l T5_11.l.r suffix10522 = some suffix10523 := by decide +kernel

private theorem ok_root_3_8_11_b8_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.r.r.v).add T3_3.l.r.v).add T4_8.l.r.v).add T5_11.l.l.v) T1_11.l.r T2_8.r.r T3_3.l.r T4_8.l.r T5_11.l.l suffix10523 = some suffix10550 := by decide +kernel

private theorem ok_root_3_8_11_b8_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.r.r.v).add T3_3.l.r.v).add T4_8.l.r.v).add T5_11.l.r.v) T1_11.l.r T2_8.r.r T3_3.l.r T4_8.l.r T5_11.l.r suffix10550 = some suffix10551 := by decide +kernel

private theorem ok_root_3_8_11_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_8.r.v).add T3_3.l.v).add T4_8.l.v).add T5_11.l.v) T1_11.l T2_8.r T3_3.l T4_8.l T5_11.l suffix10136 = some suffix10551 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_11.l T2_8.r T3_3.l T4_8.l T5_11.l suffix10137 = some suffix10551
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10327)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10301)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10201)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10171)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10170)
            · exact ok_root_3_8_11_b8_b0
            · exact ok_root_3_8_11_b8_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10200)
            · exact ok_root_3_8_11_b8_b2
            · exact ok_root_3_8_11_b8_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10235)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10234)
            · exact ok_root_3_8_11_b8_b4
            · exact ok_root_3_8_11_b8_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10268)
            · exact ok_root_3_8_11_b8_b6
            · exact ok_root_3_8_11_b8_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10305)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10303)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10302)
            · exact ok_root_3_8_11_b8_b8
            · exact ok_root_3_8_11_b8_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10304)
            · exact ok_root_3_8_11_b8_b10
            · exact ok_root_3_8_11_b8_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10307)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10306)
            · exact ok_root_3_8_11_b8_b12
            · exact ok_root_3_8_11_b8_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10326)
            · exact ok_root_3_8_11_b8_b14
            · exact ok_root_3_8_11_b8_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10492)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10392)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10361)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10360)
            · exact ok_root_3_8_11_b8_b16
            · exact ok_root_3_8_11_b8_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10391)
            · exact ok_root_3_8_11_b8_b18
            · exact ok_root_3_8_11_b8_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10426)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10425)
            · exact ok_root_3_8_11_b8_b20
            · exact ok_root_3_8_11_b8_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10459)
            · exact ok_root_3_8_11_b8_b22
            · exact ok_root_3_8_11_b8_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10496)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10494)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10493)
            · exact ok_root_3_8_11_b8_b24
            · exact ok_root_3_8_11_b8_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10495)
            · exact ok_root_3_8_11_b8_b26
            · exact ok_root_3_8_11_b8_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10523)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10522)
            · exact ok_root_3_8_11_b8_b28
            · exact ok_root_3_8_11_b8_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10550)
            · exact ok_root_3_8_11_b8_b30
            · exact ok_root_3_8_11_b8_b31

private theorem ok_root_3_8_11_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_8.r.v).add T3_3.l.v).add T4_8.l.v).add T5_11.r.v) T1_11.l T2_8.r T3_3.l T4_8.l T5_11.r suffix10551 = some suffix10570 := by decide +kernel

private theorem ok_root_3_8_11_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_8.r.v).add T3_3.l.v).add T4_8.r.v).add T5_11.l.v) T1_11.l T2_8.r T3_3.l T4_8.r T5_11.l suffix10570 = some suffix10675 := by decide +kernel

private theorem ok_root_3_8_11_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_8.r.v).add T3_3.l.v).add T4_8.r.v).add T5_11.r.v) T1_11.l T2_8.r T3_3.l T4_8.r T5_11.r suffix10675 = some suffix10691 := by decide +kernel

private theorem ok_root_3_8_11_b12_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.r.l.v).add T3_3.r.l.v).add T4_8.l.l.v).add T5_11.l.l.v) T1_11.l.l T2_8.r.l T3_3.r.l T4_8.l.l T5_11.l.l suffix10692 = some suffix10725 := by decide +kernel

private theorem ok_root_3_8_11_b12_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.r.l.v).add T3_3.r.l.v).add T4_8.l.l.v).add T5_11.l.r.v) T1_11.l.l T2_8.r.l T3_3.r.l T4_8.l.l T5_11.l.r suffix10725 = some suffix10726 := by decide +kernel

private theorem ok_root_3_8_11_b12_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.r.l.v).add T3_3.r.l.v).add T4_8.l.r.v).add T5_11.l.l.v) T1_11.l.l T2_8.r.l T3_3.r.l T4_8.l.r T5_11.l.l suffix10726 = some suffix10759 := by decide +kernel

private theorem ok_root_3_8_11_b12_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.r.l.v).add T3_3.r.l.v).add T4_8.l.r.v).add T5_11.l.r.v) T1_11.l.l T2_8.r.l T3_3.r.l T4_8.l.r T5_11.l.r suffix10759 = some suffix10792 := by decide +kernel

private theorem ok_root_3_8_11_b12_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.r.l.v).add T3_3.r.r.v).add T4_8.l.l.v).add T5_11.l.l.v) T1_11.l.l T2_8.r.l T3_3.r.r T4_8.l.l T5_11.l.l suffix10792 = some suffix10793 := by decide +kernel

private theorem ok_root_3_8_11_b12_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.r.l.v).add T3_3.r.r.v).add T4_8.l.l.v).add T5_11.l.r.v) T1_11.l.l T2_8.r.l T3_3.r.r T4_8.l.l T5_11.l.r suffix10793 = some suffix10794 := by decide +kernel

private theorem ok_root_3_8_11_b12_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.r.l.v).add T3_3.r.r.v).add T4_8.l.r.v).add T5_11.l.l.v) T1_11.l.l T2_8.r.l T3_3.r.r T4_8.l.r T5_11.l.l suffix10794 = some suffix10825 := by decide +kernel

private theorem ok_root_3_8_11_b12_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.r.l.v).add T3_3.r.r.v).add T4_8.l.r.v).add T5_11.l.r.v) T1_11.l.l T2_8.r.l T3_3.r.r T4_8.l.r T5_11.l.r suffix10825 = some suffix10851 := by decide +kernel

private theorem ok_root_3_8_11_b12_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.r.r.v).add T3_3.r.l.v).add T4_8.l.l.v).add T5_11.l.l.v) T1_11.l.l T2_8.r.r T3_3.r.l T4_8.l.l T5_11.l.l suffix10851 = some suffix10852 := by decide +kernel

private theorem ok_root_3_8_11_b12_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.r.r.v).add T3_3.r.l.v).add T4_8.l.l.v).add T5_11.l.r.v) T1_11.l.l T2_8.r.r T3_3.r.l T4_8.l.l T5_11.l.r suffix10852 = some suffix10853 := by decide +kernel

private theorem ok_root_3_8_11_b12_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.r.r.v).add T3_3.r.l.v).add T4_8.l.r.v).add T5_11.l.l.v) T1_11.l.l T2_8.r.r T3_3.r.l T4_8.l.r T5_11.l.l suffix10853 = some suffix10854 := by decide +kernel

private theorem ok_root_3_8_11_b12_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.r.r.v).add T3_3.r.l.v).add T4_8.l.r.v).add T5_11.l.r.v) T1_11.l.l T2_8.r.r T3_3.r.l T4_8.l.r T5_11.l.r suffix10854 = some suffix10855 := by decide +kernel

private theorem ok_root_3_8_11_b12_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.r.r.v).add T3_3.r.r.v).add T4_8.l.l.v).add T5_11.l.l.v) T1_11.l.l T2_8.r.r T3_3.r.r T4_8.l.l T5_11.l.l suffix10855 = some suffix10856 := by decide +kernel

private theorem ok_root_3_8_11_b12_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.r.r.v).add T3_3.r.r.v).add T4_8.l.l.v).add T5_11.l.r.v) T1_11.l.l T2_8.r.r T3_3.r.r T4_8.l.l T5_11.l.r suffix10856 = some suffix10857 := by decide +kernel

private theorem ok_root_3_8_11_b12_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.r.r.v).add T3_3.r.r.v).add T4_8.l.r.v).add T5_11.l.l.v) T1_11.l.l T2_8.r.r T3_3.r.r T4_8.l.r T5_11.l.l suffix10857 = some suffix10858 := by decide +kernel

private theorem ok_root_3_8_11_b12_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.r.r.v).add T3_3.r.r.v).add T4_8.l.r.v).add T5_11.l.r.v) T1_11.l.l T2_8.r.r T3_3.r.r T4_8.l.r T5_11.l.r suffix10858 = some suffix10859 := by decide +kernel

private theorem ok_root_3_8_11_b12_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.r.l.v).add T3_3.r.l.v).add T4_8.l.l.v).add T5_11.l.l.v) T1_11.l.r T2_8.r.l T3_3.r.l T4_8.l.l T5_11.l.l suffix10859 = some suffix10892 := by decide +kernel

private theorem ok_root_3_8_11_b12_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.r.l.v).add T3_3.r.l.v).add T4_8.l.l.v).add T5_11.l.r.v) T1_11.l.r T2_8.r.l T3_3.r.l T4_8.l.l T5_11.l.r suffix10892 = some suffix10893 := by decide +kernel

private theorem ok_root_3_8_11_b12_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.r.l.v).add T3_3.r.l.v).add T4_8.l.r.v).add T5_11.l.l.v) T1_11.l.r T2_8.r.l T3_3.r.l T4_8.l.r T5_11.l.l suffix10893 = some suffix10926 := by decide +kernel

private theorem ok_root_3_8_11_b12_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.r.l.v).add T3_3.r.l.v).add T4_8.l.r.v).add T5_11.l.r.v) T1_11.l.r T2_8.r.l T3_3.r.l T4_8.l.r T5_11.l.r suffix10926 = some suffix10959 := by decide +kernel

private theorem ok_root_3_8_11_b12_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.r.l.v).add T3_3.r.r.v).add T4_8.l.l.v).add T5_11.l.l.v) T1_11.l.r T2_8.r.l T3_3.r.r T4_8.l.l T5_11.l.l suffix10959 = some suffix10960 := by decide +kernel

private theorem ok_root_3_8_11_b12_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.r.l.v).add T3_3.r.r.v).add T4_8.l.l.v).add T5_11.l.r.v) T1_11.l.r T2_8.r.l T3_3.r.r T4_8.l.l T5_11.l.r suffix10960 = some suffix10961 := by decide +kernel

private theorem ok_root_3_8_11_b12_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.r.l.v).add T3_3.r.r.v).add T4_8.l.r.v).add T5_11.l.l.v) T1_11.l.r T2_8.r.l T3_3.r.r T4_8.l.r T5_11.l.l suffix10961 = some suffix10994 := by decide +kernel

private theorem ok_root_3_8_11_b12_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.r.l.v).add T3_3.r.r.v).add T4_8.l.r.v).add T5_11.l.r.v) T1_11.l.r T2_8.r.l T3_3.r.r T4_8.l.r T5_11.l.r suffix10994 = some suffix10995 := by decide +kernel

private theorem ok_root_3_8_11_b12_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.r.r.v).add T3_3.r.l.v).add T4_8.l.l.v).add T5_11.l.l.v) T1_11.l.r T2_8.r.r T3_3.r.l T4_8.l.l T5_11.l.l suffix10995 = some suffix11015 := by decide +kernel

private theorem ok_root_3_8_11_b12_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.r.r.v).add T3_3.r.l.v).add T4_8.l.l.v).add T5_11.l.r.v) T1_11.l.r T2_8.r.r T3_3.r.l T4_8.l.l T5_11.l.r suffix11015 = some suffix11016 := by decide +kernel

private theorem ok_root_3_8_11_b12_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.r.r.v).add T3_3.r.l.v).add T4_8.l.r.v).add T5_11.l.l.v) T1_11.l.r T2_8.r.r T3_3.r.l T4_8.l.r T5_11.l.l suffix11016 = some suffix11049 := by decide +kernel

private theorem ok_root_3_8_11_b12_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.r.r.v).add T3_3.r.l.v).add T4_8.l.r.v).add T5_11.l.r.v) T1_11.l.r T2_8.r.r T3_3.r.l T4_8.l.r T5_11.l.r suffix11049 = some suffix11050 := by decide +kernel

private theorem ok_root_3_8_11_b12_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.r.r.v).add T3_3.r.r.v).add T4_8.l.l.v).add T5_11.l.l.v) T1_11.l.r T2_8.r.r T3_3.r.r T4_8.l.l T5_11.l.l suffix11050 = some suffix11051 := by decide +kernel

private theorem ok_root_3_8_11_b12_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.r.r.v).add T3_3.r.r.v).add T4_8.l.l.v).add T5_11.l.r.v) T1_11.l.r T2_8.r.r T3_3.r.r T4_8.l.l T5_11.l.r suffix11051 = some suffix11052 := by decide +kernel

private theorem ok_root_3_8_11_b12_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.r.r.v).add T3_3.r.r.v).add T4_8.l.r.v).add T5_11.l.l.v) T1_11.l.r T2_8.r.r T3_3.r.r T4_8.l.r T5_11.l.l suffix11052 = some suffix11080 := by decide +kernel

private theorem ok_root_3_8_11_b12_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.r.r.v).add T3_3.r.r.v).add T4_8.l.r.v).add T5_11.l.r.v) T1_11.l.r T2_8.r.r T3_3.r.r T4_8.l.r T5_11.l.r suffix11080 = some suffix11081 := by decide +kernel

private theorem ok_root_3_8_11_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_8.r.v).add T3_3.r.v).add T4_8.l.v).add T5_11.l.v) T1_11.l T2_8.r T3_3.r T4_8.l T5_11.l suffix10691 = some suffix11081 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_11.l T2_8.r T3_3.r T4_8.l T5_11.l suffix10692 = some suffix11081
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10859)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10851)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10792)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10726)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10725)
            · exact ok_root_3_8_11_b12_b0
            · exact ok_root_3_8_11_b12_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10759)
            · exact ok_root_3_8_11_b12_b2
            · exact ok_root_3_8_11_b12_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10794)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10793)
            · exact ok_root_3_8_11_b12_b4
            · exact ok_root_3_8_11_b12_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10825)
            · exact ok_root_3_8_11_b12_b6
            · exact ok_root_3_8_11_b12_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10855)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10853)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10852)
            · exact ok_root_3_8_11_b12_b8
            · exact ok_root_3_8_11_b12_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10854)
            · exact ok_root_3_8_11_b12_b10
            · exact ok_root_3_8_11_b12_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10857)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10856)
            · exact ok_root_3_8_11_b12_b12
            · exact ok_root_3_8_11_b12_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10858)
            · exact ok_root_3_8_11_b12_b14
            · exact ok_root_3_8_11_b12_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10995)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10959)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10893)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10892)
            · exact ok_root_3_8_11_b12_b16
            · exact ok_root_3_8_11_b12_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10926)
            · exact ok_root_3_8_11_b12_b18
            · exact ok_root_3_8_11_b12_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10961)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10960)
            · exact ok_root_3_8_11_b12_b20
            · exact ok_root_3_8_11_b12_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10994)
            · exact ok_root_3_8_11_b12_b22
            · exact ok_root_3_8_11_b12_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11050)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11016)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11015)
            · exact ok_root_3_8_11_b12_b24
            · exact ok_root_3_8_11_b12_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11049)
            · exact ok_root_3_8_11_b12_b26
            · exact ok_root_3_8_11_b12_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11052)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11051)
            · exact ok_root_3_8_11_b12_b28
            · exact ok_root_3_8_11_b12_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11080)
            · exact ok_root_3_8_11_b12_b30
            · exact ok_root_3_8_11_b12_b31

private theorem ok_root_3_8_11_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_8.r.v).add T3_3.r.v).add T4_8.l.v).add T5_11.r.v) T1_11.l T2_8.r T3_3.r T4_8.l T5_11.r suffix11081 = some suffix11098 := by decide +kernel

private theorem ok_root_3_8_11_b14_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.r.l.v).add T3_3.r.l.v).add T4_8.r.l.v).add T5_11.l.l.v) T1_11.l.l T2_8.r.l T3_3.r.l T4_8.r.l T5_11.l.l suffix11099 = some suffix11132 := by decide +kernel

private theorem ok_root_3_8_11_b14_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.r.l.v).add T3_3.r.l.v).add T4_8.r.l.v).add T5_11.l.r.v) T1_11.l.l T2_8.r.l T3_3.r.l T4_8.r.l T5_11.l.r suffix11132 = some suffix11165 := by decide +kernel

private theorem ok_root_3_8_11_b14_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.r.l.v).add T3_3.r.l.v).add T4_8.r.r.v).add T5_11.l.l.v) T1_11.l.l T2_8.r.l T3_3.r.l T4_8.r.r T5_11.l.l suffix11165 = some suffix11179 := by decide +kernel

private theorem ok_root_3_8_11_b14_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.r.l.v).add T3_3.r.l.v).add T4_8.r.r.v).add T5_11.l.r.v) T1_11.l.l T2_8.r.l T3_3.r.l T4_8.r.r T5_11.l.r suffix11179 = some suffix11205 := by decide +kernel

private theorem ok_root_3_8_11_b14_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.r.l.v).add T3_3.r.r.v).add T4_8.r.l.v).add T5_11.l.l.v) T1_11.l.l T2_8.r.l T3_3.r.r T4_8.r.l T5_11.l.l suffix11205 = some suffix11237 := by decide +kernel

private theorem ok_root_3_8_11_b14_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.r.l.v).add T3_3.r.r.v).add T4_8.r.l.v).add T5_11.l.r.v) T1_11.l.l T2_8.r.l T3_3.r.r T4_8.r.l T5_11.l.r suffix11237 = some suffix11270 := by decide +kernel

private theorem ok_root_3_8_11_b14_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.r.l.v).add T3_3.r.r.v).add T4_8.r.r.v).add T5_11.l.l.v) T1_11.l.l T2_8.r.l T3_3.r.r T4_8.r.r T5_11.l.l suffix11270 = some suffix11271 := by decide +kernel

private theorem ok_root_3_8_11_b14_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.r.l.v).add T3_3.r.r.v).add T4_8.r.r.v).add T5_11.l.r.v) T1_11.l.l T2_8.r.l T3_3.r.r T4_8.r.r T5_11.l.r suffix11271 = some suffix11303 := by decide +kernel

private theorem ok_root_3_8_11_b14_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.r.r.v).add T3_3.r.l.v).add T4_8.r.l.v).add T5_11.l.l.v) T1_11.l.l T2_8.r.r T3_3.r.l T4_8.r.l T5_11.l.l suffix11303 = some suffix11317 := by decide +kernel

private theorem ok_root_3_8_11_b14_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.r.r.v).add T3_3.r.l.v).add T4_8.r.l.v).add T5_11.l.r.v) T1_11.l.l T2_8.r.r T3_3.r.l T4_8.r.l T5_11.l.r suffix11317 = some suffix11318 := by decide +kernel

private theorem ok_root_3_8_11_b14_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.r.r.v).add T3_3.r.l.v).add T4_8.r.r.v).add T5_11.l.l.v) T1_11.l.l T2_8.r.r T3_3.r.l T4_8.r.r T5_11.l.l suffix11318 = some suffix11319 := by decide +kernel

private theorem ok_root_3_8_11_b14_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.r.r.v).add T3_3.r.l.v).add T4_8.r.r.v).add T5_11.l.r.v) T1_11.l.l T2_8.r.r T3_3.r.l T4_8.r.r T5_11.l.r suffix11319 = some suffix11320 := by decide +kernel

private theorem ok_root_3_8_11_b14_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.r.r.v).add T3_3.r.r.v).add T4_8.r.l.v).add T5_11.l.l.v) T1_11.l.l T2_8.r.r T3_3.r.r T4_8.r.l T5_11.l.l suffix11320 = some suffix11321 := by decide +kernel

private theorem ok_root_3_8_11_b14_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.r.r.v).add T3_3.r.r.v).add T4_8.r.l.v).add T5_11.l.r.v) T1_11.l.l T2_8.r.r T3_3.r.r T4_8.r.l T5_11.l.r suffix11321 = some suffix11322 := by decide +kernel

private theorem ok_root_3_8_11_b14_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.r.r.v).add T3_3.r.r.v).add T4_8.r.r.v).add T5_11.l.l.v) T1_11.l.l T2_8.r.r T3_3.r.r T4_8.r.r T5_11.l.l suffix11322 = some suffix11323 := by decide +kernel

private theorem ok_root_3_8_11_b14_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.r.r.v).add T3_3.r.r.v).add T4_8.r.r.v).add T5_11.l.r.v) T1_11.l.l T2_8.r.r T3_3.r.r T4_8.r.r T5_11.l.r suffix11323 = some suffix11324 := by decide +kernel

private theorem ok_root_3_8_11_b14_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.r.l.v).add T3_3.r.l.v).add T4_8.r.l.v).add T5_11.l.l.v) T1_11.l.r T2_8.r.l T3_3.r.l T4_8.r.l T5_11.l.l suffix11324 = some suffix11357 := by decide +kernel

private theorem ok_root_3_8_11_b14_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.r.l.v).add T3_3.r.l.v).add T4_8.r.l.v).add T5_11.l.r.v) T1_11.l.r T2_8.r.l T3_3.r.l T4_8.r.l T5_11.l.r suffix11357 = some suffix11390 := by decide +kernel

private theorem ok_root_3_8_11_b14_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.r.l.v).add T3_3.r.l.v).add T4_8.r.r.v).add T5_11.l.l.v) T1_11.l.r T2_8.r.l T3_3.r.l T4_8.r.r T5_11.l.l suffix11390 = some suffix11391 := by decide +kernel

private theorem ok_root_3_8_11_b14_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.r.l.v).add T3_3.r.l.v).add T4_8.r.r.v).add T5_11.l.r.v) T1_11.l.r T2_8.r.l T3_3.r.l T4_8.r.r T5_11.l.r suffix11391 = some suffix11392 := by decide +kernel

private theorem ok_root_3_8_11_b14_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.r.l.v).add T3_3.r.r.v).add T4_8.r.l.v).add T5_11.l.l.v) T1_11.l.r T2_8.r.l T3_3.r.r T4_8.r.l T5_11.l.l suffix11392 = some suffix11425 := by decide +kernel

private theorem ok_root_3_8_11_b14_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.r.l.v).add T3_3.r.r.v).add T4_8.r.l.v).add T5_11.l.r.v) T1_11.l.r T2_8.r.l T3_3.r.r T4_8.r.l T5_11.l.r suffix11425 = some suffix11426 := by decide +kernel

private theorem ok_root_3_8_11_b14_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.r.l.v).add T3_3.r.r.v).add T4_8.r.r.v).add T5_11.l.l.v) T1_11.l.r T2_8.r.l T3_3.r.r T4_8.r.r T5_11.l.l suffix11426 = some suffix11427 := by decide +kernel

private theorem ok_root_3_8_11_b14_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.r.l.v).add T3_3.r.r.v).add T4_8.r.r.v).add T5_11.l.r.v) T1_11.l.r T2_8.r.l T3_3.r.r T4_8.r.r T5_11.l.r suffix11427 = some suffix11428 := by decide +kernel

private theorem ok_root_3_8_11_b14_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.r.r.v).add T3_3.r.l.v).add T4_8.r.l.v).add T5_11.l.l.v) T1_11.l.r T2_8.r.r T3_3.r.l T4_8.r.l T5_11.l.l suffix11428 = some suffix11454 := by decide +kernel

private theorem ok_root_3_8_11_b14_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.r.r.v).add T3_3.r.l.v).add T4_8.r.l.v).add T5_11.l.r.v) T1_11.l.r T2_8.r.r T3_3.r.l T4_8.r.l T5_11.l.r suffix11454 = some suffix11455 := by decide +kernel

private theorem ok_root_3_8_11_b14_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.r.r.v).add T3_3.r.l.v).add T4_8.r.r.v).add T5_11.l.l.v) T1_11.l.r T2_8.r.r T3_3.r.l T4_8.r.r T5_11.l.l suffix11455 = some suffix11456 := by decide +kernel

private theorem ok_root_3_8_11_b14_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.r.r.v).add T3_3.r.l.v).add T4_8.r.r.v).add T5_11.l.r.v) T1_11.l.r T2_8.r.r T3_3.r.l T4_8.r.r T5_11.l.r suffix11456 = some suffix11457 := by decide +kernel

private theorem ok_root_3_8_11_b14_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.r.r.v).add T3_3.r.r.v).add T4_8.r.l.v).add T5_11.l.l.v) T1_11.l.r T2_8.r.r T3_3.r.r T4_8.r.l T5_11.l.l suffix11457 = some suffix11489 := by decide +kernel

private theorem ok_root_3_8_11_b14_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.r.r.v).add T3_3.r.r.v).add T4_8.r.l.v).add T5_11.l.r.v) T1_11.l.r T2_8.r.r T3_3.r.r T4_8.r.l T5_11.l.r suffix11489 = some suffix11490 := by decide +kernel

private theorem ok_root_3_8_11_b14_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.r.r.v).add T3_3.r.r.v).add T4_8.r.r.v).add T5_11.l.l.v) T1_11.l.r T2_8.r.r T3_3.r.r T4_8.r.r T5_11.l.l suffix11490 = some suffix11491 := by decide +kernel

private theorem ok_root_3_8_11_b14_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.r.r.v).add T3_3.r.r.v).add T4_8.r.r.v).add T5_11.l.r.v) T1_11.l.r T2_8.r.r T3_3.r.r T4_8.r.r T5_11.l.r suffix11491 = some suffix11492 := by decide +kernel

private theorem ok_root_3_8_11_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_8.r.v).add T3_3.r.v).add T4_8.r.v).add T5_11.l.v) T1_11.l T2_8.r T3_3.r T4_8.r T5_11.l suffix11098 = some suffix11492 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_11.l T2_8.r T3_3.r T4_8.r T5_11.l suffix11099 = some suffix11492
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11324)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11303)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11205)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11165)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11132)
            · exact ok_root_3_8_11_b14_b0
            · exact ok_root_3_8_11_b14_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11179)
            · exact ok_root_3_8_11_b14_b2
            · exact ok_root_3_8_11_b14_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11270)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11237)
            · exact ok_root_3_8_11_b14_b4
            · exact ok_root_3_8_11_b14_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11271)
            · exact ok_root_3_8_11_b14_b6
            · exact ok_root_3_8_11_b14_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11320)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11318)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11317)
            · exact ok_root_3_8_11_b14_b8
            · exact ok_root_3_8_11_b14_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11319)
            · exact ok_root_3_8_11_b14_b10
            · exact ok_root_3_8_11_b14_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11322)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11321)
            · exact ok_root_3_8_11_b14_b12
            · exact ok_root_3_8_11_b14_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11323)
            · exact ok_root_3_8_11_b14_b14
            · exact ok_root_3_8_11_b14_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11428)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11392)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11390)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11357)
            · exact ok_root_3_8_11_b14_b16
            · exact ok_root_3_8_11_b14_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11391)
            · exact ok_root_3_8_11_b14_b18
            · exact ok_root_3_8_11_b14_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11426)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11425)
            · exact ok_root_3_8_11_b14_b20
            · exact ok_root_3_8_11_b14_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11427)
            · exact ok_root_3_8_11_b14_b22
            · exact ok_root_3_8_11_b14_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11457)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11455)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11454)
            · exact ok_root_3_8_11_b14_b24
            · exact ok_root_3_8_11_b14_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11456)
            · exact ok_root_3_8_11_b14_b26
            · exact ok_root_3_8_11_b14_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11490)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11489)
            · exact ok_root_3_8_11_b14_b28
            · exact ok_root_3_8_11_b14_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11491)
            · exact ok_root_3_8_11_b14_b30
            · exact ok_root_3_8_11_b14_b31

private theorem ok_root_3_8_11_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_8.r.v).add T3_3.r.v).add T4_8.r.v).add T5_11.r.v) T1_11.l T2_8.r T3_3.r T4_8.r T5_11.r suffix11492 = some suffix11525 := by decide +kernel

private theorem ok_root_3_8_11_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_8.l.v).add T3_3.l.v).add T4_8.l.v).add T5_11.l.v) T1_11.r T2_8.l T3_3.l T4_8.l T5_11.l suffix11525 = some suffix11621 := by decide +kernel

private theorem ok_root_3_8_11_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_8.l.v).add T3_3.l.v).add T4_8.l.v).add T5_11.r.v) T1_11.r T2_8.l T3_3.l T4_8.l T5_11.r suffix11621 = some suffix11622 := by decide +kernel

private theorem ok_root_3_8_11_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_8.l.v).add T3_3.l.v).add T4_8.r.v).add T5_11.l.v) T1_11.r T2_8.l T3_3.l T4_8.r T5_11.l suffix11622 = some suffix11641 := by decide +kernel

private theorem ok_root_3_8_11_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_8.l.v).add T3_3.l.v).add T4_8.r.v).add T5_11.r.v) T1_11.r T2_8.l T3_3.l T4_8.r T5_11.r suffix11641 = some suffix11642 := by decide +kernel

private theorem ok_root_3_8_11_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_8.l.v).add T3_3.r.v).add T4_8.l.v).add T5_11.l.v) T1_11.r T2_8.l T3_3.r T4_8.l T5_11.l suffix11642 = some suffix11659 := by decide +kernel

private theorem ok_root_3_8_11_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_8.l.v).add T3_3.r.v).add T4_8.l.v).add T5_11.r.v) T1_11.r T2_8.l T3_3.r T4_8.l T5_11.r suffix11659 = some suffix11660 := by decide +kernel

private theorem ok_root_3_8_11_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_8.l.v).add T3_3.r.v).add T4_8.r.v).add T5_11.l.v) T1_11.r T2_8.l T3_3.r T4_8.r T5_11.l suffix11660 = some suffix11677 := by decide +kernel

private theorem ok_root_3_8_11_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_8.l.v).add T3_3.r.v).add T4_8.r.v).add T5_11.r.v) T1_11.r T2_8.l T3_3.r T4_8.r T5_11.r suffix11677 = some suffix11678 := by decide +kernel

private theorem ok_root_3_8_11_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_8.r.v).add T3_3.l.v).add T4_8.l.v).add T5_11.l.v) T1_11.r T2_8.r T3_3.l T4_8.l T5_11.l suffix11678 = some suffix11815 := by decide +kernel

private theorem ok_root_3_8_11_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_8.r.v).add T3_3.l.v).add T4_8.l.v).add T5_11.r.v) T1_11.r T2_8.r T3_3.l T4_8.l T5_11.r suffix11815 = some suffix11816 := by decide +kernel

private theorem ok_root_3_8_11_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_8.r.v).add T3_3.l.v).add T4_8.r.v).add T5_11.l.v) T1_11.r T2_8.r T3_3.l T4_8.r T5_11.l suffix11816 = some suffix11832 := by decide +kernel

private theorem ok_root_3_8_11_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_8.r.v).add T3_3.l.v).add T4_8.r.v).add T5_11.r.v) T1_11.r T2_8.r T3_3.l T4_8.r T5_11.r suffix11832 = some suffix11833 := by decide +kernel

private theorem ok_root_3_8_11_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_8.r.v).add T3_3.r.v).add T4_8.l.v).add T5_11.l.v) T1_11.r T2_8.r T3_3.r T4_8.l T5_11.l suffix11833 = some suffix12026 := by decide +kernel

private theorem ok_root_3_8_11_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_8.r.v).add T3_3.r.v).add T4_8.l.v).add T5_11.r.v) T1_11.r T2_8.r T3_3.r T4_8.l T5_11.r suffix12026 = some suffix12027 := by decide +kernel

private theorem ok_root_3_8_11_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_8.r.v).add T3_3.r.v).add T4_8.r.v).add T5_11.l.v) T1_11.r T2_8.r T3_3.r T4_8.r T5_11.l suffix12027 = some suffix12060 := by decide +kernel

private theorem ok_root_3_8_11_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_8.r.v).add T3_3.r.v).add T4_8.r.v).add T5_11.r.v) T1_11.r T2_8.r T3_3.r T4_8.r T5_11.r suffix12060 = some suffix12061 := by decide +kernel

private theorem ok_root_3_8_11 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_11.v).add T2_8.v).add T3_3.v).add T4_8.v).add T5_11.v) T1_11 T2_8 T3_3 T4_8 T5_11 suffix7542 = some suffix12061 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_11 T2_8 T3_3 T4_8 T5_11 suffix7543 = some suffix12061
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11525)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10136)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9024)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8472)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8376)
            · exact ok_root_3_8_11_b0
            · exact ok_root_3_8_11_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8887)
            · exact ok_root_3_8_11_b2
            · exact ok_root_3_8_11_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9553)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9536)
            · exact ok_root_3_8_11_b4
            · exact ok_root_3_8_11_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9943)
            · exact ok_root_3_8_11_b6
            · exact ok_root_3_8_11_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10691)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10570)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10551)
            · exact ok_root_3_8_11_b8
            · exact ok_root_3_8_11_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10675)
            · exact ok_root_3_8_11_b10
            · exact ok_root_3_8_11_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11098)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11081)
            · exact ok_root_3_8_11_b12
            · exact ok_root_3_8_11_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11492)
            · exact ok_root_3_8_11_b14
            · exact ok_root_3_8_11_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11678)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11642)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11622)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11621)
            · exact ok_root_3_8_11_b16
            · exact ok_root_3_8_11_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11641)
            · exact ok_root_3_8_11_b18
            · exact ok_root_3_8_11_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11660)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11659)
            · exact ok_root_3_8_11_b20
            · exact ok_root_3_8_11_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11677)
            · exact ok_root_3_8_11_b22
            · exact ok_root_3_8_11_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11833)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11816)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11815)
            · exact ok_root_3_8_11_b24
            · exact ok_root_3_8_11_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11832)
            · exact ok_root_3_8_11_b26
            · exact ok_root_3_8_11_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12027)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12026)
            · exact ok_root_3_8_11_b28
            · exact ok_root_3_8_11_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12060)
            · exact ok_root_3_8_11_b30
            · exact ok_root_3_8_11_b31

private theorem ok_root_3_8 : run_root_3 T4_8 suffix5494 = some suffix12061 := by
  have h12 : allH [] run_root_3_8 suffix12061 = some suffix12061 := rfl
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

private theorem ok_root_3_9 : run_root_3 T4_9 suffix12061 = some suffix12148 := by decide +kernel

private theorem ok_root_3_10 : run_root_3 T4_10 suffix12148 = some suffix12150 := by decide +kernel

private theorem ok_root_3_11 : run_root_3 T4_11 suffix12150 = some suffix12150 := by decide +kernel

private theorem ok_root_3 : run_root T3_3 suffix3060 = some suffix12150 := by
  have h12 : allH [] run_root_3 suffix12150 = some suffix12150 := rfl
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

private theorem ok_root_4 : run_root T3_4 suffix12150 = some suffix12353 := by decide +kernel

private theorem ok_root_5 : run_root T3_5 suffix12353 = some suffix12359 := by decide +kernel

private theorem ok_root_6 : run_root T3_6 suffix12359 = some suffix12373 := by decide +kernel

private theorem ok_root_7 : run_root T3_7 suffix12373 = some suffix12398 := by decide +kernel

private theorem ok_root_8 : run_root T3_8 suffix12398 = some suffix12410 := by decide +kernel

private theorem ok_root_9 : run_root T3_9 suffix12410 = some suffix12415 := by decide +kernel

private theorem ok_root_10 : run_root T3_10 suffix12415 = some suffix12421 := by decide +kernel

private theorem ok_root_11 : run_root T3_11 suffix12421 = some suffix12432 := by decide +kernel

private theorem ok_root : top3L cfg t2cfg (leafLH labs2 labT2 408) ((cfg.W0.add T1_11.v).add T2_8.v) T1_11 T2_8 L3 L4 L5 suffix0 = some suffix12432 := by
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
theorem checked : subL cfg t2cfg (leafLH labs2 labT2 408) T1_11 T2_8 L3 L4 L5 hints = true :=
  congrArg Option.isSome ok_root

#print axioms checked
run_cmd do
  for ax in ← Lean.collectAxioms ``checked do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do throwError "unexpected axiom {ax}"

end NoFourMUBs.KernelAtlas.X.SC175.Replay11_08

namespace NoFourMUBs.KernelAtlas.X.SC175
open NoFourMUBs.KernelAtlas
theorem sub2_11_8 : subL cfg t2cfg (leafLH labs2 labT2 408) T1_11 T2_8 L3 L4 L5 hs_11_8 = true := by
  rw [Replay11_08.original]
  exact Replay11_08.checked
#print axioms sub2_11_8
run_cmd do
  for ax in ← Lean.collectAxioms ``sub2_11_8 do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"
end NoFourMUBs.KernelAtlas.X.SC175
