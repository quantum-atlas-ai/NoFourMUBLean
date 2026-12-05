import KernelAtlas.X.SC175.ReplaySteps
import KernelAtlas.X.SC175.L2Data
import KernelAtlas.X.SC175.HintData.Cell01_08
import KernelAtlas.Tangent2L
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay01_08
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

private theorem prepend {f : CT → List ℕ → Option (List ℕ)} {v : CT} {vs : List CT} {start next final : List ℕ}
    (first : f v start = some next) (rest : allH vs f next = some final) :
    allH (v::vs) f start = some final := by
  change (f v start).bind (allH vs f) = some final
  rw [first]
  exact rest

private noncomputable def run_root (v : CT) : List ℕ → Option (List ℕ) :=
  top4L cfg t2cfg (leafLH labs2 labT2 408) (((cfg.W0.add T1_1.v).add T2_8.v).add v.v) T1_1 T2_8 v L4 L5

private theorem ok_root_0 : run_root T3_0 suffix0 = some suffix9 := by decide +kernel

private theorem ok_root_1 : run_root T3_1 suffix9 = some suffix16 := by decide +kernel

private theorem ok_root_2 : run_root T3_2 suffix16 = some suffix35 := by decide +kernel

private theorem ok_root_3 : run_root T3_3 suffix35 = some suffix66 := by decide +kernel

private theorem ok_root_4 : run_root T3_4 suffix66 = some suffix79 := by decide +kernel

private theorem ok_root_5 : run_root T3_5 suffix79 = some suffix89 := by decide +kernel

private theorem ok_root_6 : run_root T3_6 suffix89 = some suffix138 := by decide +kernel

private noncomputable def run_root_7 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_1.v).add T2_8.v).add T3_7.v).add v.v) T1_1 T2_8 T3_7 v L5

private theorem ok_root_7_0 : run_root_7 T4_0 suffix138 = some suffix144 := by decide +kernel

private theorem ok_root_7_1 : run_root_7 T4_1 suffix144 = some suffix148 := by decide +kernel

private theorem ok_root_7_2 : run_root_7 T4_2 suffix148 = some suffix148 := by decide +kernel

private theorem ok_root_7_3 : run_root_7 T4_3 suffix148 = some suffix148 := by decide +kernel

private theorem ok_root_7_4 : run_root_7 T4_4 suffix148 = some suffix148 := by decide +kernel

private theorem ok_root_7_5 : run_root_7 T4_5 suffix148 = some suffix148 := by decide +kernel

private theorem ok_root_7_6 : run_root_7 T4_6 suffix148 = some suffix148 := by decide +kernel

private theorem ok_root_7_7 : run_root_7 T4_7 suffix148 = some suffix148 := by decide +kernel

private theorem ok_root_7_8 : run_root_7 T4_8 suffix148 = some suffix150 := by decide +kernel

private noncomputable def run_root_7_9 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_1.v).add T2_8.v).add T3_7.v).add T4_9.v).add v.v) T1_1 T2_8 T3_7 T4_9 v

private theorem ok_root_7_9_0 : run_root_7_9 T5_0 suffix150 = some suffix150 := by decide +kernel

private theorem ok_root_7_9_1 : run_root_7_9 T5_1 suffix150 = some suffix150 := by decide +kernel

private theorem ok_root_7_9_2 : run_root_7_9 T5_2 suffix150 = some suffix150 := by decide +kernel

private theorem ok_root_7_9_3 : run_root_7_9 T5_3 suffix150 = some suffix150 := by decide +kernel

private theorem ok_root_7_9_4 : run_root_7_9 T5_4 suffix150 = some suffix150 := by decide +kernel

private theorem ok_root_7_9_5 : run_root_7_9 T5_5 suffix150 = some suffix153 := by decide +kernel

private theorem ok_root_7_9_6_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_8.l.v).add T3_7.l.v).add T4_9.l.v).add T5_6.l.v) T1_1.l T2_8.l T3_7.l T4_9.l T5_6.l suffix154 = some suffix158 := by decide +kernel

private theorem ok_root_7_9_6_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_8.l.v).add T3_7.l.v).add T4_9.l.v).add T5_6.r.v) T1_1.l T2_8.l T3_7.l T4_9.l T5_6.r suffix158 = some suffix175 := by decide +kernel

private theorem ok_root_7_9_6_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_8.l.v).add T3_7.l.v).add T4_9.r.v).add T5_6.l.v) T1_1.l T2_8.l T3_7.l T4_9.r T5_6.l suffix175 = some suffix308 := by decide +kernel

private theorem ok_root_7_9_6_b3_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.l.l.v).add T3_7.l.l.v).add T4_9.r.l.v).add T5_6.r.l.v) T1_1.l.l T2_8.l.l T3_7.l.l T4_9.r.l T5_6.r.l suffix309 = some suffix310 := by decide +kernel

private theorem ok_root_7_9_6_b3_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.l.l.v).add T3_7.l.l.v).add T4_9.r.l.v).add T5_6.r.r.v) T1_1.l.l T2_8.l.l T3_7.l.l T4_9.r.l T5_6.r.r suffix310 = some suffix311 := by decide +kernel

private theorem ok_root_7_9_6_b3_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.l.l.v).add T3_7.l.l.v).add T4_9.r.r.v).add T5_6.r.l.v) T1_1.l.l T2_8.l.l T3_7.l.l T4_9.r.r T5_6.r.l suffix311 = some suffix312 := by decide +kernel

private theorem ok_root_7_9_6_b3_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.l.l.v).add T3_7.l.l.v).add T4_9.r.r.v).add T5_6.r.r.v) T1_1.l.l T2_8.l.l T3_7.l.l T4_9.r.r T5_6.r.r suffix312 = some suffix313 := by decide +kernel

private theorem ok_root_7_9_6_b3_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.l.l.v).add T3_7.l.r.v).add T4_9.r.l.v).add T5_6.r.l.v) T1_1.l.l T2_8.l.l T3_7.l.r T4_9.r.l T5_6.r.l suffix313 = some suffix346 := by decide +kernel

private theorem ok_root_7_9_6_b3_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.l.l.v).add T3_7.l.r.v).add T4_9.r.l.v).add T5_6.r.r.v) T1_1.l.l T2_8.l.l T3_7.l.r T4_9.r.l T5_6.r.r suffix346 = some suffix373 := by decide +kernel

private theorem ok_root_7_9_6_b3_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.l.l.v).add T3_7.l.r.v).add T4_9.r.r.v).add T5_6.r.l.v) T1_1.l.l T2_8.l.l T3_7.l.r T4_9.r.r T5_6.r.l suffix373 = some suffix406 := by decide +kernel

private theorem ok_root_7_9_6_b3_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.l.l.v).add T3_7.l.r.v).add T4_9.r.r.v).add T5_6.r.r.v) T1_1.l.l T2_8.l.l T3_7.l.r T4_9.r.r T5_6.r.r suffix406 = some suffix439 := by decide +kernel

private theorem ok_root_7_9_6_b3_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.l.r.v).add T3_7.l.l.v).add T4_9.r.l.v).add T5_6.r.l.v) T1_1.l.l T2_8.l.r T3_7.l.l T4_9.r.l T5_6.r.l suffix439 = some suffix440 := by decide +kernel

private theorem ok_root_7_9_6_b3_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.l.r.v).add T3_7.l.l.v).add T4_9.r.l.v).add T5_6.r.r.v) T1_1.l.l T2_8.l.r T3_7.l.l T4_9.r.l T5_6.r.r suffix440 = some suffix441 := by decide +kernel

private theorem ok_root_7_9_6_b3_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.l.r.v).add T3_7.l.l.v).add T4_9.r.r.v).add T5_6.r.l.v) T1_1.l.l T2_8.l.r T3_7.l.l T4_9.r.r T5_6.r.l suffix441 = some suffix442 := by decide +kernel

private theorem ok_root_7_9_6_b3_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.l.r.v).add T3_7.l.l.v).add T4_9.r.r.v).add T5_6.r.r.v) T1_1.l.l T2_8.l.r T3_7.l.l T4_9.r.r T5_6.r.r suffix442 = some suffix443 := by decide +kernel

private theorem ok_root_7_9_6_b3_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.l.r.v).add T3_7.l.r.v).add T4_9.r.l.v).add T5_6.r.l.v) T1_1.l.l T2_8.l.r T3_7.l.r T4_9.r.l T5_6.r.l suffix443 = some suffix470 := by decide +kernel

private theorem ok_root_7_9_6_b3_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.l.r.v).add T3_7.l.r.v).add T4_9.r.l.v).add T5_6.r.r.v) T1_1.l.l T2_8.l.r T3_7.l.r T4_9.r.l T5_6.r.r suffix470 = some suffix500 := by decide +kernel

private theorem ok_root_7_9_6_b3_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.l.r.v).add T3_7.l.r.v).add T4_9.r.r.v).add T5_6.r.l.v) T1_1.l.l T2_8.l.r T3_7.l.r T4_9.r.r T5_6.r.l suffix500 = some suffix533 := by decide +kernel

private theorem ok_root_7_9_6_b3_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.l.r.v).add T3_7.l.r.v).add T4_9.r.r.v).add T5_6.r.r.v) T1_1.l.l T2_8.l.r T3_7.l.r T4_9.r.r T5_6.r.r suffix533 = some suffix566 := by decide +kernel

private theorem ok_root_7_9_6_b3_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_8.l.l.v).add T3_7.l.l.v).add T4_9.r.l.v).add T5_6.r.l.v) T1_1.l.r T2_8.l.l T3_7.l.l T4_9.r.l T5_6.r.l suffix566 = some suffix567 := by decide +kernel

private theorem ok_root_7_9_6_b3_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_8.l.l.v).add T3_7.l.l.v).add T4_9.r.l.v).add T5_6.r.r.v) T1_1.l.r T2_8.l.l T3_7.l.l T4_9.r.l T5_6.r.r suffix567 = some suffix568 := by decide +kernel

private theorem ok_root_7_9_6_b3_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_8.l.l.v).add T3_7.l.l.v).add T4_9.r.r.v).add T5_6.r.l.v) T1_1.l.r T2_8.l.l T3_7.l.l T4_9.r.r T5_6.r.l suffix568 = some suffix569 := by decide +kernel

private theorem ok_root_7_9_6_b3_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_8.l.l.v).add T3_7.l.l.v).add T4_9.r.r.v).add T5_6.r.r.v) T1_1.l.r T2_8.l.l T3_7.l.l T4_9.r.r T5_6.r.r suffix569 = some suffix570 := by decide +kernel

private theorem ok_root_7_9_6_b3_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_8.l.l.v).add T3_7.l.r.v).add T4_9.r.l.v).add T5_6.r.l.v) T1_1.l.r T2_8.l.l T3_7.l.r T4_9.r.l T5_6.r.l suffix570 = some suffix599 := by decide +kernel

private theorem ok_root_7_9_6_b3_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_8.l.l.v).add T3_7.l.r.v).add T4_9.r.l.v).add T5_6.r.r.v) T1_1.l.r T2_8.l.l T3_7.l.r T4_9.r.l T5_6.r.r suffix599 = some suffix622 := by decide +kernel

private theorem ok_root_7_9_6_b3_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_8.l.l.v).add T3_7.l.r.v).add T4_9.r.r.v).add T5_6.r.l.v) T1_1.l.r T2_8.l.l T3_7.l.r T4_9.r.r T5_6.r.l suffix622 = some suffix655 := by decide +kernel

private theorem ok_root_7_9_6_b3_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_8.l.l.v).add T3_7.l.r.v).add T4_9.r.r.v).add T5_6.r.r.v) T1_1.l.r T2_8.l.l T3_7.l.r T4_9.r.r T5_6.r.r suffix655 = some suffix687 := by decide +kernel

private theorem ok_root_7_9_6_b3_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_8.l.r.v).add T3_7.l.l.v).add T4_9.r.l.v).add T5_6.r.l.v) T1_1.l.r T2_8.l.r T3_7.l.l T4_9.r.l T5_6.r.l suffix687 = some suffix688 := by decide +kernel

private theorem ok_root_7_9_6_b3_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_8.l.r.v).add T3_7.l.l.v).add T4_9.r.l.v).add T5_6.r.r.v) T1_1.l.r T2_8.l.r T3_7.l.l T4_9.r.l T5_6.r.r suffix688 = some suffix689 := by decide +kernel

private theorem ok_root_7_9_6_b3_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_8.l.r.v).add T3_7.l.l.v).add T4_9.r.r.v).add T5_6.r.l.v) T1_1.l.r T2_8.l.r T3_7.l.l T4_9.r.r T5_6.r.l suffix689 = some suffix690 := by decide +kernel

private theorem ok_root_7_9_6_b3_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_8.l.r.v).add T3_7.l.l.v).add T4_9.r.r.v).add T5_6.r.r.v) T1_1.l.r T2_8.l.r T3_7.l.l T4_9.r.r T5_6.r.r suffix690 = some suffix691 := by decide +kernel

private theorem ok_root_7_9_6_b3_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_8.l.r.v).add T3_7.l.r.v).add T4_9.r.l.v).add T5_6.r.l.v) T1_1.l.r T2_8.l.r T3_7.l.r T4_9.r.l T5_6.r.l suffix691 = some suffix713 := by decide +kernel

private theorem ok_root_7_9_6_b3_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_8.l.r.v).add T3_7.l.r.v).add T4_9.r.l.v).add T5_6.r.r.v) T1_1.l.r T2_8.l.r T3_7.l.r T4_9.r.l T5_6.r.r suffix713 = some suffix746 := by decide +kernel

private theorem ok_root_7_9_6_b3_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_8.l.r.v).add T3_7.l.r.v).add T4_9.r.r.v).add T5_6.r.l.v) T1_1.l.r T2_8.l.r T3_7.l.r T4_9.r.r T5_6.r.l suffix746 = some suffix779 := by decide +kernel

private theorem ok_root_7_9_6_b3_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_8.l.r.v).add T3_7.l.r.v).add T4_9.r.r.v).add T5_6.r.r.v) T1_1.l.r T2_8.l.r T3_7.l.r T4_9.r.r T5_6.r.r suffix779 = some suffix812 := by decide +kernel

private theorem ok_root_7_9_6_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_8.l.v).add T3_7.l.v).add T4_9.r.v).add T5_6.r.v) T1_1.l T2_8.l T3_7.l T4_9.r T5_6.r suffix308 = some suffix812 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_1.l T2_8.l T3_7.l T4_9.r T5_6.r suffix309 = some suffix812
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix566)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix439)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix313)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix311)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix310)
            · exact ok_root_7_9_6_b3_b0
            · exact ok_root_7_9_6_b3_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix312)
            · exact ok_root_7_9_6_b3_b2
            · exact ok_root_7_9_6_b3_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix373)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix346)
            · exact ok_root_7_9_6_b3_b4
            · exact ok_root_7_9_6_b3_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix406)
            · exact ok_root_7_9_6_b3_b6
            · exact ok_root_7_9_6_b3_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix443)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix441)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix440)
            · exact ok_root_7_9_6_b3_b8
            · exact ok_root_7_9_6_b3_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix442)
            · exact ok_root_7_9_6_b3_b10
            · exact ok_root_7_9_6_b3_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix500)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix470)
            · exact ok_root_7_9_6_b3_b12
            · exact ok_root_7_9_6_b3_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix533)
            · exact ok_root_7_9_6_b3_b14
            · exact ok_root_7_9_6_b3_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix687)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix570)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix568)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix567)
            · exact ok_root_7_9_6_b3_b16
            · exact ok_root_7_9_6_b3_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix569)
            · exact ok_root_7_9_6_b3_b18
            · exact ok_root_7_9_6_b3_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix622)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix599)
            · exact ok_root_7_9_6_b3_b20
            · exact ok_root_7_9_6_b3_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix655)
            · exact ok_root_7_9_6_b3_b22
            · exact ok_root_7_9_6_b3_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix691)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix689)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix688)
            · exact ok_root_7_9_6_b3_b24
            · exact ok_root_7_9_6_b3_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix690)
            · exact ok_root_7_9_6_b3_b26
            · exact ok_root_7_9_6_b3_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix746)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix713)
            · exact ok_root_7_9_6_b3_b28
            · exact ok_root_7_9_6_b3_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix779)
            · exact ok_root_7_9_6_b3_b30
            · exact ok_root_7_9_6_b3_b31

private theorem ok_root_7_9_6_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_8.l.v).add T3_7.r.v).add T4_9.l.v).add T5_6.l.v) T1_1.l T2_8.l T3_7.r T4_9.l T5_6.l suffix812 = some suffix814 := by decide +kernel

private theorem ok_root_7_9_6_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_8.l.v).add T3_7.r.v).add T4_9.l.v).add T5_6.r.v) T1_1.l T2_8.l T3_7.r T4_9.l T5_6.r suffix814 = some suffix819 := by decide +kernel

private theorem ok_root_7_9_6_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_8.l.v).add T3_7.r.v).add T4_9.r.v).add T5_6.l.v) T1_1.l T2_8.l T3_7.r T4_9.r T5_6.l suffix819 = some suffix938 := by decide +kernel

private theorem ok_root_7_9_6_b7_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.l.l.v).add T3_7.r.l.v).add T4_9.r.l.v).add T5_6.r.l.v) T1_1.l.l T2_8.l.l T3_7.r.l T4_9.r.l T5_6.r.l suffix939 = some suffix964 := by decide +kernel

private theorem ok_root_7_9_6_b7_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.l.l.v).add T3_7.r.l.v).add T4_9.r.l.v).add T5_6.r.r.v) T1_1.l.l T2_8.l.l T3_7.r.l T4_9.r.l T5_6.r.r suffix964 = some suffix978 := by decide +kernel

private theorem ok_root_7_9_6_b7_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.l.l.v).add T3_7.r.l.v).add T4_9.r.r.v).add T5_6.r.l.v) T1_1.l.l T2_8.l.l T3_7.r.l T4_9.r.r T5_6.r.l suffix978 = some suffix1011 := by decide +kernel

private theorem ok_root_7_9_6_b7_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.l.l.v).add T3_7.r.l.v).add T4_9.r.r.v).add T5_6.r.r.v) T1_1.l.l T2_8.l.l T3_7.r.l T4_9.r.r T5_6.r.r suffix1011 = some suffix1042 := by decide +kernel

private theorem ok_root_7_9_6_b7_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.l.l.v).add T3_7.r.r.v).add T4_9.r.l.v).add T5_6.r.l.v) T1_1.l.l T2_8.l.l T3_7.r.r T4_9.r.l T5_6.r.l suffix1042 = some suffix1043 := by decide +kernel

private theorem ok_root_7_9_6_b7_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.l.l.v).add T3_7.r.r.v).add T4_9.r.l.v).add T5_6.r.r.v) T1_1.l.l T2_8.l.l T3_7.r.r T4_9.r.l T5_6.r.r suffix1043 = some suffix1044 := by decide +kernel

private theorem ok_root_7_9_6_b7_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.l.l.v).add T3_7.r.r.v).add T4_9.r.r.v).add T5_6.r.l.v) T1_1.l.l T2_8.l.l T3_7.r.r T4_9.r.r T5_6.r.l suffix1044 = some suffix1065 := by decide +kernel

private theorem ok_root_7_9_6_b7_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.l.l.v).add T3_7.r.r.v).add T4_9.r.r.v).add T5_6.r.r.v) T1_1.l.l T2_8.l.l T3_7.r.r T4_9.r.r T5_6.r.r suffix1065 = some suffix1066 := by decide +kernel

private theorem ok_root_7_9_6_b7_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.l.r.v).add T3_7.r.l.v).add T4_9.r.l.v).add T5_6.r.l.v) T1_1.l.l T2_8.l.r T3_7.r.l T4_9.r.l T5_6.r.l suffix1066 = some suffix1081 := by decide +kernel

private theorem ok_root_7_9_6_b7_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.l.r.v).add T3_7.r.l.v).add T4_9.r.l.v).add T5_6.r.r.v) T1_1.l.l T2_8.l.r T3_7.r.l T4_9.r.l T5_6.r.r suffix1081 = some suffix1102 := by decide +kernel

private theorem ok_root_7_9_6_b7_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.l.r.v).add T3_7.r.l.v).add T4_9.r.r.v).add T5_6.r.l.v) T1_1.l.l T2_8.l.r T3_7.r.l T4_9.r.r T5_6.r.l suffix1102 = some suffix1135 := by decide +kernel

private theorem ok_root_7_9_6_b7_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.l.r.v).add T3_7.r.l.v).add T4_9.r.r.v).add T5_6.r.r.v) T1_1.l.l T2_8.l.r T3_7.r.l T4_9.r.r T5_6.r.r suffix1135 = some suffix1168 := by decide +kernel

private theorem ok_root_7_9_6_b7_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.l.r.v).add T3_7.r.r.v).add T4_9.r.l.v).add T5_6.r.l.v) T1_1.l.l T2_8.l.r T3_7.r.r T4_9.r.l T5_6.r.l suffix1168 = some suffix1169 := by decide +kernel

private theorem ok_root_7_9_6_b7_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.l.r.v).add T3_7.r.r.v).add T4_9.r.l.v).add T5_6.r.r.v) T1_1.l.l T2_8.l.r T3_7.r.r T4_9.r.l T5_6.r.r suffix1169 = some suffix1170 := by decide +kernel

private theorem ok_root_7_9_6_b7_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.l.r.v).add T3_7.r.r.v).add T4_9.r.r.v).add T5_6.r.l.v) T1_1.l.l T2_8.l.r T3_7.r.r T4_9.r.r T5_6.r.l suffix1170 = some suffix1194 := by decide +kernel

private theorem ok_root_7_9_6_b7_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.l.r.v).add T3_7.r.r.v).add T4_9.r.r.v).add T5_6.r.r.v) T1_1.l.l T2_8.l.r T3_7.r.r T4_9.r.r T5_6.r.r suffix1194 = some suffix1220 := by decide +kernel

private theorem ok_root_7_9_6_b7_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_8.l.l.v).add T3_7.r.l.v).add T4_9.r.l.v).add T5_6.r.l.v) T1_1.l.r T2_8.l.l T3_7.r.l T4_9.r.l T5_6.r.l suffix1220 = some suffix1241 := by decide +kernel

private theorem ok_root_7_9_6_b7_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_8.l.l.v).add T3_7.r.l.v).add T4_9.r.l.v).add T5_6.r.r.v) T1_1.l.r T2_8.l.l T3_7.r.l T4_9.r.l T5_6.r.r suffix1241 = some suffix1258 := by decide +kernel

private theorem ok_root_7_9_6_b7_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_8.l.l.v).add T3_7.r.l.v).add T4_9.r.r.v).add T5_6.r.l.v) T1_1.l.r T2_8.l.l T3_7.r.l T4_9.r.r T5_6.r.l suffix1258 = some suffix1291 := by decide +kernel

private theorem ok_root_7_9_6_b7_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_8.l.l.v).add T3_7.r.l.v).add T4_9.r.r.v).add T5_6.r.r.v) T1_1.l.r T2_8.l.l T3_7.r.l T4_9.r.r T5_6.r.r suffix1291 = some suffix1324 := by decide +kernel

private theorem ok_root_7_9_6_b7_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_8.l.l.v).add T3_7.r.r.v).add T4_9.r.l.v).add T5_6.r.l.v) T1_1.l.r T2_8.l.l T3_7.r.r T4_9.r.l T5_6.r.l suffix1324 = some suffix1325 := by decide +kernel

private theorem ok_root_7_9_6_b7_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_8.l.l.v).add T3_7.r.r.v).add T4_9.r.l.v).add T5_6.r.r.v) T1_1.l.r T2_8.l.l T3_7.r.r T4_9.r.l T5_6.r.r suffix1325 = some suffix1326 := by decide +kernel

private theorem ok_root_7_9_6_b7_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_8.l.l.v).add T3_7.r.r.v).add T4_9.r.r.v).add T5_6.r.l.v) T1_1.l.r T2_8.l.l T3_7.r.r T4_9.r.r T5_6.r.l suffix1326 = some suffix1347 := by decide +kernel

private theorem ok_root_7_9_6_b7_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_8.l.l.v).add T3_7.r.r.v).add T4_9.r.r.v).add T5_6.r.r.v) T1_1.l.r T2_8.l.l T3_7.r.r T4_9.r.r T5_6.r.r suffix1347 = some suffix1348 := by decide +kernel

private theorem ok_root_7_9_6_b7_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_8.l.r.v).add T3_7.r.l.v).add T4_9.r.l.v).add T5_6.r.l.v) T1_1.l.r T2_8.l.r T3_7.r.l T4_9.r.l T5_6.r.l suffix1348 = some suffix1364 := by decide +kernel

private theorem ok_root_7_9_6_b7_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_8.l.r.v).add T3_7.r.l.v).add T4_9.r.l.v).add T5_6.r.r.v) T1_1.l.r T2_8.l.r T3_7.r.l T4_9.r.l T5_6.r.r suffix1364 = some suffix1388 := by decide +kernel

private theorem ok_root_7_9_6_b7_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_8.l.r.v).add T3_7.r.l.v).add T4_9.r.r.v).add T5_6.r.l.v) T1_1.l.r T2_8.l.r T3_7.r.l T4_9.r.r T5_6.r.l suffix1388 = some suffix1421 := by decide +kernel

private theorem ok_root_7_9_6_b7_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_8.l.r.v).add T3_7.r.l.v).add T4_9.r.r.v).add T5_6.r.r.v) T1_1.l.r T2_8.l.r T3_7.r.l T4_9.r.r T5_6.r.r suffix1421 = some suffix1454 := by decide +kernel

private theorem ok_root_7_9_6_b7_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_8.l.r.v).add T3_7.r.r.v).add T4_9.r.l.v).add T5_6.r.l.v) T1_1.l.r T2_8.l.r T3_7.r.r T4_9.r.l T5_6.r.l suffix1454 = some suffix1455 := by decide +kernel

private theorem ok_root_7_9_6_b7_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_8.l.r.v).add T3_7.r.r.v).add T4_9.r.l.v).add T5_6.r.r.v) T1_1.l.r T2_8.l.r T3_7.r.r T4_9.r.l T5_6.r.r suffix1455 = some suffix1456 := by decide +kernel

private theorem ok_root_7_9_6_b7_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_8.l.r.v).add T3_7.r.r.v).add T4_9.r.r.v).add T5_6.r.l.v) T1_1.l.r T2_8.l.r T3_7.r.r T4_9.r.r T5_6.r.l suffix1456 = some suffix1482 := by decide +kernel

private theorem ok_root_7_9_6_b7_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_8.l.r.v).add T3_7.r.r.v).add T4_9.r.r.v).add T5_6.r.r.v) T1_1.l.r T2_8.l.r T3_7.r.r T4_9.r.r T5_6.r.r suffix1482 = some suffix1515 := by decide +kernel

private theorem ok_root_7_9_6_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_8.l.v).add T3_7.r.v).add T4_9.r.v).add T5_6.r.v) T1_1.l T2_8.l T3_7.r T4_9.r T5_6.r suffix938 = some suffix1515 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_1.l T2_8.l T3_7.r T4_9.r T5_6.r suffix939 = some suffix1515
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1220)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1066)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1042)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix978)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix964)
            · exact ok_root_7_9_6_b7_b0
            · exact ok_root_7_9_6_b7_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1011)
            · exact ok_root_7_9_6_b7_b2
            · exact ok_root_7_9_6_b7_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1044)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1043)
            · exact ok_root_7_9_6_b7_b4
            · exact ok_root_7_9_6_b7_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1065)
            · exact ok_root_7_9_6_b7_b6
            · exact ok_root_7_9_6_b7_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1168)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1102)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1081)
            · exact ok_root_7_9_6_b7_b8
            · exact ok_root_7_9_6_b7_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1135)
            · exact ok_root_7_9_6_b7_b10
            · exact ok_root_7_9_6_b7_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1170)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1169)
            · exact ok_root_7_9_6_b7_b12
            · exact ok_root_7_9_6_b7_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1194)
            · exact ok_root_7_9_6_b7_b14
            · exact ok_root_7_9_6_b7_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1348)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1324)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1258)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1241)
            · exact ok_root_7_9_6_b7_b16
            · exact ok_root_7_9_6_b7_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1291)
            · exact ok_root_7_9_6_b7_b18
            · exact ok_root_7_9_6_b7_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1326)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1325)
            · exact ok_root_7_9_6_b7_b20
            · exact ok_root_7_9_6_b7_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1347)
            · exact ok_root_7_9_6_b7_b22
            · exact ok_root_7_9_6_b7_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1454)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1388)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1364)
            · exact ok_root_7_9_6_b7_b24
            · exact ok_root_7_9_6_b7_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1421)
            · exact ok_root_7_9_6_b7_b26
            · exact ok_root_7_9_6_b7_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1456)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1455)
            · exact ok_root_7_9_6_b7_b28
            · exact ok_root_7_9_6_b7_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1482)
            · exact ok_root_7_9_6_b7_b30
            · exact ok_root_7_9_6_b7_b31

private theorem ok_root_7_9_6_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_8.r.v).add T3_7.l.v).add T4_9.l.v).add T5_6.l.v) T1_1.l T2_8.r T3_7.l T4_9.l T5_6.l suffix1515 = some suffix1515 := by decide +kernel

private theorem ok_root_7_9_6_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_8.r.v).add T3_7.l.v).add T4_9.l.v).add T5_6.r.v) T1_1.l T2_8.r T3_7.l T4_9.l T5_6.r suffix1515 = some suffix1516 := by decide +kernel

private theorem ok_root_7_9_6_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_8.r.v).add T3_7.l.v).add T4_9.r.v).add T5_6.l.v) T1_1.l T2_8.r T3_7.l T4_9.r T5_6.l suffix1516 = some suffix1520 := by decide +kernel

private theorem ok_root_7_9_6_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_8.r.v).add T3_7.l.v).add T4_9.r.v).add T5_6.r.v) T1_1.l T2_8.r T3_7.l T4_9.r T5_6.r suffix1520 = some suffix1704 := by decide +kernel

private theorem ok_root_7_9_6_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_8.r.v).add T3_7.r.v).add T4_9.l.v).add T5_6.l.v) T1_1.l T2_8.r T3_7.r T4_9.l T5_6.l suffix1704 = some suffix1704 := by decide +kernel

private theorem ok_root_7_9_6_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_8.r.v).add T3_7.r.v).add T4_9.l.v).add T5_6.r.v) T1_1.l T2_8.r T3_7.r T4_9.l T5_6.r suffix1704 = some suffix1705 := by decide +kernel

private theorem ok_root_7_9_6_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_8.r.v).add T3_7.r.v).add T4_9.r.v).add T5_6.l.v) T1_1.l T2_8.r T3_7.r T4_9.r T5_6.l suffix1705 = some suffix1708 := by decide +kernel

private theorem ok_root_7_9_6_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_8.r.v).add T3_7.r.v).add T4_9.r.v).add T5_6.r.v) T1_1.l T2_8.r T3_7.r T4_9.r T5_6.r suffix1708 = some suffix1921 := by decide +kernel

private theorem ok_root_7_9_6_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_8.l.v).add T3_7.l.v).add T4_9.l.v).add T5_6.l.v) T1_1.r T2_8.l T3_7.l T4_9.l T5_6.l suffix1921 = some suffix1922 := by decide +kernel

private theorem ok_root_7_9_6_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_8.l.v).add T3_7.l.v).add T4_9.l.v).add T5_6.r.v) T1_1.r T2_8.l T3_7.l T4_9.l T5_6.r suffix1922 = some suffix1923 := by decide +kernel

private theorem ok_root_7_9_6_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_8.l.v).add T3_7.l.v).add T4_9.r.v).add T5_6.l.v) T1_1.r T2_8.l T3_7.l T4_9.r T5_6.l suffix1923 = some suffix1927 := by decide +kernel

private theorem ok_root_7_9_6_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_8.l.v).add T3_7.l.v).add T4_9.r.v).add T5_6.r.v) T1_1.r T2_8.l T3_7.l T4_9.r T5_6.r suffix1927 = some suffix2023 := by decide +kernel

private theorem ok_root_7_9_6_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_8.l.v).add T3_7.r.v).add T4_9.l.v).add T5_6.l.v) T1_1.r T2_8.l T3_7.r T4_9.l T5_6.l suffix2023 = some suffix2024 := by decide +kernel

private theorem ok_root_7_9_6_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_8.l.v).add T3_7.r.v).add T4_9.l.v).add T5_6.r.v) T1_1.r T2_8.l T3_7.r T4_9.l T5_6.r suffix2024 = some suffix2025 := by decide +kernel

private theorem ok_root_7_9_6_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_8.l.v).add T3_7.r.v).add T4_9.r.v).add T5_6.l.v) T1_1.r T2_8.l T3_7.r T4_9.r T5_6.l suffix2025 = some suffix2031 := by decide +kernel

private theorem ok_root_7_9_6_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_8.l.v).add T3_7.r.v).add T4_9.r.v).add T5_6.r.v) T1_1.r T2_8.l T3_7.r T4_9.r T5_6.r suffix2031 = some suffix2158 := by decide +kernel

private theorem ok_root_7_9_6_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_8.r.v).add T3_7.l.v).add T4_9.l.v).add T5_6.l.v) T1_1.r T2_8.r T3_7.l T4_9.l T5_6.l suffix2158 = some suffix2158 := by decide +kernel

private theorem ok_root_7_9_6_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_8.r.v).add T3_7.l.v).add T4_9.l.v).add T5_6.r.v) T1_1.r T2_8.r T3_7.l T4_9.l T5_6.r suffix2158 = some suffix2159 := by decide +kernel

private theorem ok_root_7_9_6_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_8.r.v).add T3_7.l.v).add T4_9.r.v).add T5_6.l.v) T1_1.r T2_8.r T3_7.l T4_9.r T5_6.l suffix2159 = some suffix2159 := by decide +kernel

private theorem ok_root_7_9_6_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_8.r.v).add T3_7.l.v).add T4_9.r.v).add T5_6.r.v) T1_1.r T2_8.r T3_7.l T4_9.r T5_6.r suffix2159 = some suffix2193 := by decide +kernel

private theorem ok_root_7_9_6_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_8.r.v).add T3_7.r.v).add T4_9.l.v).add T5_6.l.v) T1_1.r T2_8.r T3_7.r T4_9.l T5_6.l suffix2193 = some suffix2193 := by decide +kernel

private theorem ok_root_7_9_6_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_8.r.v).add T3_7.r.v).add T4_9.l.v).add T5_6.r.v) T1_1.r T2_8.r T3_7.r T4_9.l T5_6.r suffix2193 = some suffix2194 := by decide +kernel

private theorem ok_root_7_9_6_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_8.r.v).add T3_7.r.v).add T4_9.r.v).add T5_6.l.v) T1_1.r T2_8.r T3_7.r T4_9.r T5_6.l suffix2194 = some suffix2195 := by decide +kernel

private theorem ok_root_7_9_6_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_8.r.v).add T3_7.r.v).add T4_9.r.v).add T5_6.r.v) T1_1.r T2_8.r T3_7.r T4_9.r T5_6.r suffix2195 = some suffix2263 := by decide +kernel

private theorem ok_root_7_9_6 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_1.v).add T2_8.v).add T3_7.v).add T4_9.v).add T5_6.v) T1_1 T2_8 T3_7 T4_9 T5_6 suffix153 = some suffix2263 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_1 T2_8 T3_7 T4_9 T5_6 suffix154 = some suffix2263
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1921)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1515)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix812)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix175)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix158)
            · exact ok_root_7_9_6_b0
            · exact ok_root_7_9_6_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix308)
            · exact ok_root_7_9_6_b2
            · exact ok_root_7_9_6_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix819)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix814)
            · exact ok_root_7_9_6_b4
            · exact ok_root_7_9_6_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix938)
            · exact ok_root_7_9_6_b6
            · exact ok_root_7_9_6_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1704)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1516)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1515)
            · exact ok_root_7_9_6_b8
            · exact ok_root_7_9_6_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1520)
            · exact ok_root_7_9_6_b10
            · exact ok_root_7_9_6_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1705)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1704)
            · exact ok_root_7_9_6_b12
            · exact ok_root_7_9_6_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1708)
            · exact ok_root_7_9_6_b14
            · exact ok_root_7_9_6_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2158)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2023)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1923)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1922)
            · exact ok_root_7_9_6_b16
            · exact ok_root_7_9_6_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1927)
            · exact ok_root_7_9_6_b18
            · exact ok_root_7_9_6_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2025)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2024)
            · exact ok_root_7_9_6_b20
            · exact ok_root_7_9_6_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2031)
            · exact ok_root_7_9_6_b22
            · exact ok_root_7_9_6_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2193)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2159)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2158)
            · exact ok_root_7_9_6_b24
            · exact ok_root_7_9_6_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2159)
            · exact ok_root_7_9_6_b26
            · exact ok_root_7_9_6_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2194)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2193)
            · exact ok_root_7_9_6_b28
            · exact ok_root_7_9_6_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2195)
            · exact ok_root_7_9_6_b30
            · exact ok_root_7_9_6_b31

private theorem ok_root_7_9_7_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_8.l.v).add T3_7.l.v).add T4_9.l.v).add T5_7.l.v) T1_1.l T2_8.l T3_7.l T4_9.l T5_7.l suffix2264 = some suffix2266 := by decide +kernel

private theorem ok_root_7_9_7_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_8.l.v).add T3_7.l.v).add T4_9.l.v).add T5_7.r.v) T1_1.l T2_8.l T3_7.l T4_9.l T5_7.r suffix2266 = some suffix2266 := by decide +kernel

private theorem ok_root_7_9_7_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_8.l.v).add T3_7.l.v).add T4_9.r.v).add T5_7.l.v) T1_1.l T2_8.l T3_7.l T4_9.r T5_7.l suffix2266 = some suffix2364 := by decide +kernel

private theorem ok_root_7_9_7_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_8.l.v).add T3_7.l.v).add T4_9.r.v).add T5_7.r.v) T1_1.l T2_8.l T3_7.l T4_9.r T5_7.r suffix2364 = some suffix2365 := by decide +kernel

private theorem ok_root_7_9_7_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_8.l.v).add T3_7.r.v).add T4_9.l.v).add T5_7.l.v) T1_1.l T2_8.l T3_7.r T4_9.l T5_7.l suffix2365 = some suffix2366 := by decide +kernel

private theorem ok_root_7_9_7_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_8.l.v).add T3_7.r.v).add T4_9.l.v).add T5_7.r.v) T1_1.l T2_8.l T3_7.r T4_9.l T5_7.r suffix2366 = some suffix2366 := by decide +kernel

private theorem ok_root_7_9_7_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_8.l.v).add T3_7.r.v).add T4_9.r.v).add T5_7.l.v) T1_1.l T2_8.l T3_7.r T4_9.r T5_7.l suffix2366 = some suffix2455 := by decide +kernel

private theorem ok_root_7_9_7_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_8.l.v).add T3_7.r.v).add T4_9.r.v).add T5_7.r.v) T1_1.l T2_8.l T3_7.r T4_9.r T5_7.r suffix2455 = some suffix2455 := by decide +kernel

private theorem ok_root_7_9_7_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_8.r.v).add T3_7.l.v).add T4_9.l.v).add T5_7.l.v) T1_1.l T2_8.r T3_7.l T4_9.l T5_7.l suffix2455 = some suffix2456 := by decide +kernel

private theorem ok_root_7_9_7_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_8.r.v).add T3_7.l.v).add T4_9.l.v).add T5_7.r.v) T1_1.l T2_8.r T3_7.l T4_9.l T5_7.r suffix2456 = some suffix2456 := by decide +kernel

private theorem ok_root_7_9_7_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_8.r.v).add T3_7.l.v).add T4_9.r.v).add T5_7.l.v) T1_1.l T2_8.r T3_7.l T4_9.r T5_7.l suffix2456 = some suffix2597 := by decide +kernel

private theorem ok_root_7_9_7_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_8.r.v).add T3_7.l.v).add T4_9.r.v).add T5_7.r.v) T1_1.l T2_8.r T3_7.l T4_9.r T5_7.r suffix2597 = some suffix2600 := by decide +kernel

private theorem ok_root_7_9_7_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_8.r.v).add T3_7.r.v).add T4_9.l.v).add T5_7.l.v) T1_1.l T2_8.r T3_7.r T4_9.l T5_7.l suffix2600 = some suffix2601 := by decide +kernel

private theorem ok_root_7_9_7_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_8.r.v).add T3_7.r.v).add T4_9.l.v).add T5_7.r.v) T1_1.l T2_8.r T3_7.r T4_9.l T5_7.r suffix2601 = some suffix2601 := by decide +kernel

private theorem ok_root_7_9_7_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_8.r.v).add T3_7.r.v).add T4_9.r.v).add T5_7.l.v) T1_1.l T2_8.r T3_7.r T4_9.r T5_7.l suffix2601 = some suffix2806 := by decide +kernel

private theorem ok_root_7_9_7_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_8.r.v).add T3_7.r.v).add T4_9.r.v).add T5_7.r.v) T1_1.l T2_8.r T3_7.r T4_9.r T5_7.r suffix2806 = some suffix2809 := by decide +kernel

private theorem ok_root_7_9_7_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_8.l.v).add T3_7.l.v).add T4_9.l.v).add T5_7.l.v) T1_1.r T2_8.l T3_7.l T4_9.l T5_7.l suffix2809 = some suffix2810 := by decide +kernel

private theorem ok_root_7_9_7_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_8.l.v).add T3_7.l.v).add T4_9.l.v).add T5_7.r.v) T1_1.r T2_8.l T3_7.l T4_9.l T5_7.r suffix2810 = some suffix2810 := by decide +kernel

private theorem ok_root_7_9_7_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_8.l.v).add T3_7.l.v).add T4_9.r.v).add T5_7.l.v) T1_1.r T2_8.l T3_7.l T4_9.r T5_7.l suffix2810 = some suffix2852 := by decide +kernel

private theorem ok_root_7_9_7_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_8.l.v).add T3_7.l.v).add T4_9.r.v).add T5_7.r.v) T1_1.r T2_8.l T3_7.l T4_9.r T5_7.r suffix2852 = some suffix2853 := by decide +kernel

private theorem ok_root_7_9_7_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_8.l.v).add T3_7.r.v).add T4_9.l.v).add T5_7.l.v) T1_1.r T2_8.l T3_7.r T4_9.l T5_7.l suffix2853 = some suffix2854 := by decide +kernel

private theorem ok_root_7_9_7_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_8.l.v).add T3_7.r.v).add T4_9.l.v).add T5_7.r.v) T1_1.r T2_8.l T3_7.r T4_9.l T5_7.r suffix2854 = some suffix2854 := by decide +kernel

private theorem ok_root_7_9_7_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_8.l.v).add T3_7.r.v).add T4_9.r.v).add T5_7.l.v) T1_1.r T2_8.l T3_7.r T4_9.r T5_7.l suffix2854 = some suffix2935 := by decide +kernel

private theorem ok_root_7_9_7_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_8.l.v).add T3_7.r.v).add T4_9.r.v).add T5_7.r.v) T1_1.r T2_8.l T3_7.r T4_9.r T5_7.r suffix2935 = some suffix2936 := by decide +kernel

private theorem ok_root_7_9_7_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_8.r.v).add T3_7.l.v).add T4_9.l.v).add T5_7.l.v) T1_1.r T2_8.r T3_7.l T4_9.l T5_7.l suffix2936 = some suffix2937 := by decide +kernel

private theorem ok_root_7_9_7_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_8.r.v).add T3_7.l.v).add T4_9.l.v).add T5_7.r.v) T1_1.r T2_8.r T3_7.l T4_9.l T5_7.r suffix2937 = some suffix2937 := by decide +kernel

private theorem ok_root_7_9_7_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_8.r.v).add T3_7.l.v).add T4_9.r.v).add T5_7.l.v) T1_1.r T2_8.r T3_7.l T4_9.r T5_7.l suffix2937 = some suffix3034 := by decide +kernel

private theorem ok_root_7_9_7_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_8.r.v).add T3_7.l.v).add T4_9.r.v).add T5_7.r.v) T1_1.r T2_8.r T3_7.l T4_9.r T5_7.r suffix3034 = some suffix3038 := by decide +kernel

private theorem ok_root_7_9_7_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_8.r.v).add T3_7.r.v).add T4_9.l.v).add T5_7.l.v) T1_1.r T2_8.r T3_7.r T4_9.l T5_7.l suffix3038 = some suffix3039 := by decide +kernel

private theorem ok_root_7_9_7_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_8.r.v).add T3_7.r.v).add T4_9.l.v).add T5_7.r.v) T1_1.r T2_8.r T3_7.r T4_9.l T5_7.r suffix3039 = some suffix3039 := by decide +kernel

private theorem ok_root_7_9_7_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_8.r.v).add T3_7.r.v).add T4_9.r.v).add T5_7.l.v) T1_1.r T2_8.r T3_7.r T4_9.r T5_7.l suffix3039 = some suffix3218 := by decide +kernel

private theorem ok_root_7_9_7_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_8.r.v).add T3_7.r.v).add T4_9.r.v).add T5_7.r.v) T1_1.r T2_8.r T3_7.r T4_9.r T5_7.r suffix3218 = some suffix3225 := by decide +kernel

private theorem ok_root_7_9_7 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_1.v).add T2_8.v).add T3_7.v).add T4_9.v).add T5_7.v) T1_1 T2_8 T3_7 T4_9 T5_7 suffix2263 = some suffix3225 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_1 T2_8 T3_7 T4_9 T5_7 suffix2264 = some suffix3225
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2809)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2455)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2365)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2266)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2266)
            · exact ok_root_7_9_7_b0
            · exact ok_root_7_9_7_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2364)
            · exact ok_root_7_9_7_b2
            · exact ok_root_7_9_7_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2366)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2366)
            · exact ok_root_7_9_7_b4
            · exact ok_root_7_9_7_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2455)
            · exact ok_root_7_9_7_b6
            · exact ok_root_7_9_7_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2600)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2456)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2456)
            · exact ok_root_7_9_7_b8
            · exact ok_root_7_9_7_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2597)
            · exact ok_root_7_9_7_b10
            · exact ok_root_7_9_7_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2601)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2601)
            · exact ok_root_7_9_7_b12
            · exact ok_root_7_9_7_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2806)
            · exact ok_root_7_9_7_b14
            · exact ok_root_7_9_7_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2936)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2853)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2810)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2810)
            · exact ok_root_7_9_7_b16
            · exact ok_root_7_9_7_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2852)
            · exact ok_root_7_9_7_b18
            · exact ok_root_7_9_7_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2854)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2854)
            · exact ok_root_7_9_7_b20
            · exact ok_root_7_9_7_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2935)
            · exact ok_root_7_9_7_b22
            · exact ok_root_7_9_7_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3038)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2937)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2937)
            · exact ok_root_7_9_7_b24
            · exact ok_root_7_9_7_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3034)
            · exact ok_root_7_9_7_b26
            · exact ok_root_7_9_7_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3039)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3039)
            · exact ok_root_7_9_7_b28
            · exact ok_root_7_9_7_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3218)
            · exact ok_root_7_9_7_b30
            · exact ok_root_7_9_7_b31

private theorem ok_root_7_9_8 : run_root_7_9 T5_8 suffix3225 = some suffix3226 := by decide +kernel

private theorem ok_root_7_9_9 : run_root_7_9 T5_9 suffix3226 = some suffix3226 := by decide +kernel

private theorem ok_root_7_9_10 : run_root_7_9 T5_10 suffix3226 = some suffix3226 := by decide +kernel

private theorem ok_root_7_9_11 : run_root_7_9 T5_11 suffix3226 = some suffix3226 := by decide +kernel

private theorem ok_root_7_9 : run_root_7 T4_9 suffix150 = some suffix3226 := by
  have h12 : allH [] run_root_7_9 suffix3226 = some suffix3226 := rfl
  have h11 := prepend (f := run_root_7_9) ok_root_7_9_11 h12
  have h10 := prepend (f := run_root_7_9) ok_root_7_9_10 h11
  have h9 := prepend (f := run_root_7_9) ok_root_7_9_9 h10
  have h8 := prepend (f := run_root_7_9) ok_root_7_9_8 h9
  have h7 := prepend (f := run_root_7_9) ok_root_7_9_7 h8
  have h6 := prepend (f := run_root_7_9) ok_root_7_9_6 h7
  have h5 := prepend (f := run_root_7_9) ok_root_7_9_5 h6
  have h4 := prepend (f := run_root_7_9) ok_root_7_9_4 h5
  have h3 := prepend (f := run_root_7_9) ok_root_7_9_3 h4
  have h2 := prepend (f := run_root_7_9) ok_root_7_9_2 h3
  have h1 := prepend (f := run_root_7_9) ok_root_7_9_1 h2
  have h0 := prepend (f := run_root_7_9) ok_root_7_9_0 h1
  exact h0

private noncomputable def run_root_7_10 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_1.v).add T2_8.v).add T3_7.v).add T4_10.v).add v.v) T1_1 T2_8 T3_7 T4_10 v

private theorem ok_root_7_10_0 : run_root_7_10 T5_0 suffix3226 = some suffix3226 := by decide +kernel

private theorem ok_root_7_10_1 : run_root_7_10 T5_1 suffix3226 = some suffix3226 := by decide +kernel

private theorem ok_root_7_10_2 : run_root_7_10 T5_2 suffix3226 = some suffix3226 := by decide +kernel

private theorem ok_root_7_10_3 : run_root_7_10 T5_3 suffix3226 = some suffix3226 := by decide +kernel

private theorem ok_root_7_10_4 : run_root_7_10 T5_4 suffix3226 = some suffix3226 := by decide +kernel

private theorem ok_root_7_10_5 : run_root_7_10 T5_5 suffix3226 = some suffix3229 := by decide +kernel

private theorem ok_root_7_10_6_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_8.l.v).add T3_7.l.v).add T4_10.l.v).add T5_6.l.v) T1_1.l T2_8.l T3_7.l T4_10.l T5_6.l suffix3230 = some suffix3362 := by decide +kernel

private theorem ok_root_7_10_6_b1_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.l.l.v).add T3_7.l.l.v).add T4_10.l.l.v).add T5_6.r.l.v) T1_1.l.l T2_8.l.l T3_7.l.l T4_10.l.l T5_6.r.l suffix3363 = some suffix3364 := by decide +kernel

private theorem ok_root_7_10_6_b1_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.l.l.v).add T3_7.l.l.v).add T4_10.l.l.v).add T5_6.r.r.v) T1_1.l.l T2_8.l.l T3_7.l.l T4_10.l.l T5_6.r.r suffix3364 = some suffix3365 := by decide +kernel

private theorem ok_root_7_10_6_b1_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.l.l.v).add T3_7.l.l.v).add T4_10.l.r.v).add T5_6.r.l.v) T1_1.l.l T2_8.l.l T3_7.l.l T4_10.l.r T5_6.r.l suffix3365 = some suffix3366 := by decide +kernel

private theorem ok_root_7_10_6_b1_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.l.l.v).add T3_7.l.l.v).add T4_10.l.r.v).add T5_6.r.r.v) T1_1.l.l T2_8.l.l T3_7.l.l T4_10.l.r T5_6.r.r suffix3366 = some suffix3367 := by decide +kernel

private theorem ok_root_7_10_6_b1_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.l.l.v).add T3_7.l.r.v).add T4_10.l.l.v).add T5_6.r.l.v) T1_1.l.l T2_8.l.l T3_7.l.r T4_10.l.l T5_6.r.l suffix3367 = some suffix3400 := by decide +kernel

private theorem ok_root_7_10_6_b1_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.l.l.v).add T3_7.l.r.v).add T4_10.l.l.v).add T5_6.r.r.v) T1_1.l.l T2_8.l.l T3_7.l.r T4_10.l.l T5_6.r.r suffix3400 = some suffix3433 := by decide +kernel

private theorem ok_root_7_10_6_b1_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.l.l.v).add T3_7.l.r.v).add T4_10.l.r.v).add T5_6.r.l.v) T1_1.l.l T2_8.l.l T3_7.l.r T4_10.l.r T5_6.r.l suffix3433 = some suffix3465 := by decide +kernel

private theorem ok_root_7_10_6_b1_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.l.l.v).add T3_7.l.r.v).add T4_10.l.r.v).add T5_6.r.r.v) T1_1.l.l T2_8.l.l T3_7.l.r T4_10.l.r T5_6.r.r suffix3465 = some suffix3498 := by decide +kernel

private theorem ok_root_7_10_6_b1_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.l.r.v).add T3_7.l.l.v).add T4_10.l.l.v).add T5_6.r.l.v) T1_1.l.l T2_8.l.r T3_7.l.l T4_10.l.l T5_6.r.l suffix3498 = some suffix3499 := by decide +kernel

private theorem ok_root_7_10_6_b1_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.l.r.v).add T3_7.l.l.v).add T4_10.l.l.v).add T5_6.r.r.v) T1_1.l.l T2_8.l.r T3_7.l.l T4_10.l.l T5_6.r.r suffix3499 = some suffix3500 := by decide +kernel

private theorem ok_root_7_10_6_b1_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.l.r.v).add T3_7.l.l.v).add T4_10.l.r.v).add T5_6.r.l.v) T1_1.l.l T2_8.l.r T3_7.l.l T4_10.l.r T5_6.r.l suffix3500 = some suffix3501 := by decide +kernel

private theorem ok_root_7_10_6_b1_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.l.r.v).add T3_7.l.l.v).add T4_10.l.r.v).add T5_6.r.r.v) T1_1.l.l T2_8.l.r T3_7.l.l T4_10.l.r T5_6.r.r suffix3501 = some suffix3502 := by decide +kernel

private theorem ok_root_7_10_6_b1_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.l.r.v).add T3_7.l.r.v).add T4_10.l.l.v).add T5_6.r.l.v) T1_1.l.l T2_8.l.r T3_7.l.r T4_10.l.l T5_6.r.l suffix3502 = some suffix3535 := by decide +kernel

private theorem ok_root_7_10_6_b1_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.l.r.v).add T3_7.l.r.v).add T4_10.l.l.v).add T5_6.r.r.v) T1_1.l.l T2_8.l.r T3_7.l.r T4_10.l.l T5_6.r.r suffix3535 = some suffix3568 := by decide +kernel

private theorem ok_root_7_10_6_b1_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.l.r.v).add T3_7.l.r.v).add T4_10.l.r.v).add T5_6.r.l.v) T1_1.l.l T2_8.l.r T3_7.l.r T4_10.l.r T5_6.r.l suffix3568 = some suffix3601 := by decide +kernel

private theorem ok_root_7_10_6_b1_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.l.r.v).add T3_7.l.r.v).add T4_10.l.r.v).add T5_6.r.r.v) T1_1.l.l T2_8.l.r T3_7.l.r T4_10.l.r T5_6.r.r suffix3601 = some suffix3634 := by decide +kernel

private theorem ok_root_7_10_6_b1_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_8.l.l.v).add T3_7.l.l.v).add T4_10.l.l.v).add T5_6.r.l.v) T1_1.l.r T2_8.l.l T3_7.l.l T4_10.l.l T5_6.r.l suffix3634 = some suffix3635 := by decide +kernel

private theorem ok_root_7_10_6_b1_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_8.l.l.v).add T3_7.l.l.v).add T4_10.l.l.v).add T5_6.r.r.v) T1_1.l.r T2_8.l.l T3_7.l.l T4_10.l.l T5_6.r.r suffix3635 = some suffix3636 := by decide +kernel

private theorem ok_root_7_10_6_b1_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_8.l.l.v).add T3_7.l.l.v).add T4_10.l.r.v).add T5_6.r.l.v) T1_1.l.r T2_8.l.l T3_7.l.l T4_10.l.r T5_6.r.l suffix3636 = some suffix3637 := by decide +kernel

private theorem ok_root_7_10_6_b1_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_8.l.l.v).add T3_7.l.l.v).add T4_10.l.r.v).add T5_6.r.r.v) T1_1.l.r T2_8.l.l T3_7.l.l T4_10.l.r T5_6.r.r suffix3637 = some suffix3638 := by decide +kernel

private theorem ok_root_7_10_6_b1_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_8.l.l.v).add T3_7.l.r.v).add T4_10.l.l.v).add T5_6.r.l.v) T1_1.l.r T2_8.l.l T3_7.l.r T4_10.l.l T5_6.r.l suffix3638 = some suffix3668 := by decide +kernel

private theorem ok_root_7_10_6_b1_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_8.l.l.v).add T3_7.l.r.v).add T4_10.l.l.v).add T5_6.r.r.v) T1_1.l.r T2_8.l.l T3_7.l.r T4_10.l.l T5_6.r.r suffix3668 = some suffix3701 := by decide +kernel

private theorem ok_root_7_10_6_b1_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_8.l.l.v).add T3_7.l.r.v).add T4_10.l.r.v).add T5_6.r.l.v) T1_1.l.r T2_8.l.l T3_7.l.r T4_10.l.r T5_6.r.l suffix3701 = some suffix3718 := by decide +kernel

private theorem ok_root_7_10_6_b1_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_8.l.l.v).add T3_7.l.r.v).add T4_10.l.r.v).add T5_6.r.r.v) T1_1.l.r T2_8.l.l T3_7.l.r T4_10.l.r T5_6.r.r suffix3718 = some suffix3744 := by decide +kernel

private theorem ok_root_7_10_6_b1_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_8.l.r.v).add T3_7.l.l.v).add T4_10.l.l.v).add T5_6.r.l.v) T1_1.l.r T2_8.l.r T3_7.l.l T4_10.l.l T5_6.r.l suffix3744 = some suffix3745 := by decide +kernel

private theorem ok_root_7_10_6_b1_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_8.l.r.v).add T3_7.l.l.v).add T4_10.l.l.v).add T5_6.r.r.v) T1_1.l.r T2_8.l.r T3_7.l.l T4_10.l.l T5_6.r.r suffix3745 = some suffix3746 := by decide +kernel

private theorem ok_root_7_10_6_b1_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_8.l.r.v).add T3_7.l.l.v).add T4_10.l.r.v).add T5_6.r.l.v) T1_1.l.r T2_8.l.r T3_7.l.l T4_10.l.r T5_6.r.l suffix3746 = some suffix3747 := by decide +kernel

private theorem ok_root_7_10_6_b1_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_8.l.r.v).add T3_7.l.l.v).add T4_10.l.r.v).add T5_6.r.r.v) T1_1.l.r T2_8.l.r T3_7.l.l T4_10.l.r T5_6.r.r suffix3747 = some suffix3748 := by decide +kernel

private theorem ok_root_7_10_6_b1_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_8.l.r.v).add T3_7.l.r.v).add T4_10.l.l.v).add T5_6.r.l.v) T1_1.l.r T2_8.l.r T3_7.l.r T4_10.l.l T5_6.r.l suffix3748 = some suffix3781 := by decide +kernel

private theorem ok_root_7_10_6_b1_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_8.l.r.v).add T3_7.l.r.v).add T4_10.l.l.v).add T5_6.r.r.v) T1_1.l.r T2_8.l.r T3_7.l.r T4_10.l.l T5_6.r.r suffix3781 = some suffix3814 := by decide +kernel

private theorem ok_root_7_10_6_b1_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_8.l.r.v).add T3_7.l.r.v).add T4_10.l.r.v).add T5_6.r.l.v) T1_1.l.r T2_8.l.r T3_7.l.r T4_10.l.r T5_6.r.l suffix3814 = some suffix3844 := by decide +kernel

private theorem ok_root_7_10_6_b1_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_8.l.r.v).add T3_7.l.r.v).add T4_10.l.r.v).add T5_6.r.r.v) T1_1.l.r T2_8.l.r T3_7.l.r T4_10.l.r T5_6.r.r suffix3844 = some suffix3877 := by decide +kernel

private theorem ok_root_7_10_6_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_8.l.v).add T3_7.l.v).add T4_10.l.v).add T5_6.r.v) T1_1.l T2_8.l T3_7.l T4_10.l T5_6.r suffix3362 = some suffix3877 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_1.l T2_8.l T3_7.l T4_10.l T5_6.r suffix3363 = some suffix3877
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3634)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3498)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3367)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3365)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3364)
            · exact ok_root_7_10_6_b1_b0
            · exact ok_root_7_10_6_b1_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3366)
            · exact ok_root_7_10_6_b1_b2
            · exact ok_root_7_10_6_b1_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3433)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3400)
            · exact ok_root_7_10_6_b1_b4
            · exact ok_root_7_10_6_b1_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3465)
            · exact ok_root_7_10_6_b1_b6
            · exact ok_root_7_10_6_b1_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3502)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3500)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3499)
            · exact ok_root_7_10_6_b1_b8
            · exact ok_root_7_10_6_b1_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3501)
            · exact ok_root_7_10_6_b1_b10
            · exact ok_root_7_10_6_b1_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3568)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3535)
            · exact ok_root_7_10_6_b1_b12
            · exact ok_root_7_10_6_b1_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3601)
            · exact ok_root_7_10_6_b1_b14
            · exact ok_root_7_10_6_b1_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3744)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3638)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3636)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3635)
            · exact ok_root_7_10_6_b1_b16
            · exact ok_root_7_10_6_b1_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3637)
            · exact ok_root_7_10_6_b1_b18
            · exact ok_root_7_10_6_b1_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3701)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3668)
            · exact ok_root_7_10_6_b1_b20
            · exact ok_root_7_10_6_b1_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3718)
            · exact ok_root_7_10_6_b1_b22
            · exact ok_root_7_10_6_b1_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3748)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3746)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3745)
            · exact ok_root_7_10_6_b1_b24
            · exact ok_root_7_10_6_b1_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3747)
            · exact ok_root_7_10_6_b1_b26
            · exact ok_root_7_10_6_b1_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3814)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3781)
            · exact ok_root_7_10_6_b1_b28
            · exact ok_root_7_10_6_b1_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3844)
            · exact ok_root_7_10_6_b1_b30
            · exact ok_root_7_10_6_b1_b31

private theorem ok_root_7_10_6_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_8.l.v).add T3_7.l.v).add T4_10.r.v).add T5_6.l.v) T1_1.l T2_8.l T3_7.l T4_10.r T5_6.l suffix3877 = some suffix3880 := by decide +kernel

private theorem ok_root_7_10_6_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_8.l.v).add T3_7.l.v).add T4_10.r.v).add T5_6.r.v) T1_1.l T2_8.l T3_7.l T4_10.r T5_6.r suffix3880 = some suffix4019 := by decide +kernel

private theorem ok_root_7_10_6_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_8.l.v).add T3_7.r.v).add T4_10.l.v).add T5_6.l.v) T1_1.l T2_8.l T3_7.r T4_10.l T5_6.l suffix4019 = some suffix4252 := by decide +kernel

private theorem ok_root_7_10_6_b5_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.l.l.v).add T3_7.r.l.v).add T4_10.l.l.v).add T5_6.r.l.v) T1_1.l.l T2_8.l.l T3_7.r.l T4_10.l.l T5_6.r.l suffix4253 = some suffix4286 := by decide +kernel

private theorem ok_root_7_10_6_b5_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.l.l.v).add T3_7.r.l.v).add T4_10.l.l.v).add T5_6.r.r.v) T1_1.l.l T2_8.l.l T3_7.r.l T4_10.l.l T5_6.r.r suffix4286 = some suffix4319 := by decide +kernel

private theorem ok_root_7_10_6_b5_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.l.l.v).add T3_7.r.l.v).add T4_10.l.r.v).add T5_6.r.l.v) T1_1.l.l T2_8.l.l T3_7.r.l T4_10.l.r T5_6.r.l suffix4319 = some suffix4352 := by decide +kernel

private theorem ok_root_7_10_6_b5_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.l.l.v).add T3_7.r.l.v).add T4_10.l.r.v).add T5_6.r.r.v) T1_1.l.l T2_8.l.l T3_7.r.l T4_10.l.r T5_6.r.r suffix4352 = some suffix4385 := by decide +kernel

private theorem ok_root_7_10_6_b5_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.l.l.v).add T3_7.r.r.v).add T4_10.l.l.v).add T5_6.r.l.v) T1_1.l.l T2_8.l.l T3_7.r.r T4_10.l.l T5_6.r.l suffix4385 = some suffix4413 := by decide +kernel

private theorem ok_root_7_10_6_b5_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.l.l.v).add T3_7.r.r.v).add T4_10.l.l.v).add T5_6.r.r.v) T1_1.l.l T2_8.l.l T3_7.r.r T4_10.l.l T5_6.r.r suffix4413 = some suffix4414 := by decide +kernel

private theorem ok_root_7_10_6_b5_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.l.l.v).add T3_7.r.r.v).add T4_10.l.r.v).add T5_6.r.l.v) T1_1.l.l T2_8.l.l T3_7.r.r T4_10.l.r T5_6.r.l suffix4414 = some suffix4433 := by decide +kernel

private theorem ok_root_7_10_6_b5_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.l.l.v).add T3_7.r.r.v).add T4_10.l.r.v).add T5_6.r.r.v) T1_1.l.l T2_8.l.l T3_7.r.r T4_10.l.r T5_6.r.r suffix4433 = some suffix4434 := by decide +kernel

private theorem ok_root_7_10_6_b5_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.l.r.v).add T3_7.r.l.v).add T4_10.l.l.v).add T5_6.r.l.v) T1_1.l.l T2_8.l.r T3_7.r.l T4_10.l.l T5_6.r.l suffix4434 = some suffix4467 := by decide +kernel

private theorem ok_root_7_10_6_b5_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.l.r.v).add T3_7.r.l.v).add T4_10.l.l.v).add T5_6.r.r.v) T1_1.l.l T2_8.l.r T3_7.r.l T4_10.l.l T5_6.r.r suffix4467 = some suffix4500 := by decide +kernel

private theorem ok_root_7_10_6_b5_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.l.r.v).add T3_7.r.l.v).add T4_10.l.r.v).add T5_6.r.l.v) T1_1.l.l T2_8.l.r T3_7.r.l T4_10.l.r T5_6.r.l suffix4500 = some suffix4533 := by decide +kernel

private theorem ok_root_7_10_6_b5_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.l.r.v).add T3_7.r.l.v).add T4_10.l.r.v).add T5_6.r.r.v) T1_1.l.l T2_8.l.r T3_7.r.l T4_10.l.r T5_6.r.r suffix4533 = some suffix4566 := by decide +kernel

private theorem ok_root_7_10_6_b5_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.l.r.v).add T3_7.r.r.v).add T4_10.l.l.v).add T5_6.r.l.v) T1_1.l.l T2_8.l.r T3_7.r.r T4_10.l.l T5_6.r.l suffix4566 = some suffix4599 := by decide +kernel

private theorem ok_root_7_10_6_b5_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.l.r.v).add T3_7.r.r.v).add T4_10.l.l.v).add T5_6.r.r.v) T1_1.l.l T2_8.l.r T3_7.r.r T4_10.l.l T5_6.r.r suffix4599 = some suffix4632 := by decide +kernel

private theorem ok_root_7_10_6_b5_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.l.r.v).add T3_7.r.r.v).add T4_10.l.r.v).add T5_6.r.l.v) T1_1.l.l T2_8.l.r T3_7.r.r T4_10.l.r T5_6.r.l suffix4632 = some suffix4665 := by decide +kernel

private theorem ok_root_7_10_6_b5_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.l.r.v).add T3_7.r.r.v).add T4_10.l.r.v).add T5_6.r.r.v) T1_1.l.l T2_8.l.r T3_7.r.r T4_10.l.r T5_6.r.r suffix4665 = some suffix4698 := by decide +kernel

private theorem ok_root_7_10_6_b5_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_8.l.l.v).add T3_7.r.l.v).add T4_10.l.l.v).add T5_6.r.l.v) T1_1.l.r T2_8.l.l T3_7.r.l T4_10.l.l T5_6.r.l suffix4698 = some suffix4731 := by decide +kernel

private theorem ok_root_7_10_6_b5_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_8.l.l.v).add T3_7.r.l.v).add T4_10.l.l.v).add T5_6.r.r.v) T1_1.l.r T2_8.l.l T3_7.r.l T4_10.l.l T5_6.r.r suffix4731 = some suffix4764 := by decide +kernel

private theorem ok_root_7_10_6_b5_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_8.l.l.v).add T3_7.r.l.v).add T4_10.l.r.v).add T5_6.r.l.v) T1_1.l.r T2_8.l.l T3_7.r.l T4_10.l.r T5_6.r.l suffix4764 = some suffix4790 := by decide +kernel

private theorem ok_root_7_10_6_b5_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_8.l.l.v).add T3_7.r.l.v).add T4_10.l.r.v).add T5_6.r.r.v) T1_1.l.r T2_8.l.l T3_7.r.l T4_10.l.r T5_6.r.r suffix4790 = some suffix4819 := by decide +kernel

private theorem ok_root_7_10_6_b5_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_8.l.l.v).add T3_7.r.r.v).add T4_10.l.l.v).add T5_6.r.l.v) T1_1.l.r T2_8.l.l T3_7.r.r T4_10.l.l T5_6.r.l suffix4819 = some suffix4846 := by decide +kernel

private theorem ok_root_7_10_6_b5_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_8.l.l.v).add T3_7.r.r.v).add T4_10.l.l.v).add T5_6.r.r.v) T1_1.l.r T2_8.l.l T3_7.r.r T4_10.l.l T5_6.r.r suffix4846 = some suffix4872 := by decide +kernel

private theorem ok_root_7_10_6_b5_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_8.l.l.v).add T3_7.r.r.v).add T4_10.l.r.v).add T5_6.r.l.v) T1_1.l.r T2_8.l.l T3_7.r.r T4_10.l.r T5_6.r.l suffix4872 = some suffix4880 := by decide +kernel

private theorem ok_root_7_10_6_b5_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_8.l.l.v).add T3_7.r.r.v).add T4_10.l.r.v).add T5_6.r.r.v) T1_1.l.r T2_8.l.l T3_7.r.r T4_10.l.r T5_6.r.r suffix4880 = some suffix4897 := by decide +kernel

private theorem ok_root_7_10_6_b5_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_8.l.r.v).add T3_7.r.l.v).add T4_10.l.l.v).add T5_6.r.l.v) T1_1.l.r T2_8.l.r T3_7.r.l T4_10.l.l T5_6.r.l suffix4897 = some suffix4930 := by decide +kernel

private theorem ok_root_7_10_6_b5_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_8.l.r.v).add T3_7.r.l.v).add T4_10.l.l.v).add T5_6.r.r.v) T1_1.l.r T2_8.l.r T3_7.r.l T4_10.l.l T5_6.r.r suffix4930 = some suffix4963 := by decide +kernel

private theorem ok_root_7_10_6_b5_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_8.l.r.v).add T3_7.r.l.v).add T4_10.l.r.v).add T5_6.r.l.v) T1_1.l.r T2_8.l.r T3_7.r.l T4_10.l.r T5_6.r.l suffix4963 = some suffix4996 := by decide +kernel

private theorem ok_root_7_10_6_b5_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_8.l.r.v).add T3_7.r.l.v).add T4_10.l.r.v).add T5_6.r.r.v) T1_1.l.r T2_8.l.r T3_7.r.l T4_10.l.r T5_6.r.r suffix4996 = some suffix5029 := by decide +kernel

private theorem ok_root_7_10_6_b5_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_8.l.r.v).add T3_7.r.r.v).add T4_10.l.l.v).add T5_6.r.l.v) T1_1.l.r T2_8.l.r T3_7.r.r T4_10.l.l T5_6.r.l suffix5029 = some suffix5062 := by decide +kernel

private theorem ok_root_7_10_6_b5_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_8.l.r.v).add T3_7.r.r.v).add T4_10.l.l.v).add T5_6.r.r.v) T1_1.l.r T2_8.l.r T3_7.r.r T4_10.l.l T5_6.r.r suffix5062 = some suffix5095 := by decide +kernel

private theorem ok_root_7_10_6_b5_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_8.l.r.v).add T3_7.r.r.v).add T4_10.l.r.v).add T5_6.r.l.v) T1_1.l.r T2_8.l.r T3_7.r.r T4_10.l.r T5_6.r.l suffix5095 = some suffix5125 := by decide +kernel

private theorem ok_root_7_10_6_b5_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_8.l.r.v).add T3_7.r.r.v).add T4_10.l.r.v).add T5_6.r.r.v) T1_1.l.r T2_8.l.r T3_7.r.r T4_10.l.r T5_6.r.r suffix5125 = some suffix5158 := by decide +kernel

private theorem ok_root_7_10_6_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_8.l.v).add T3_7.r.v).add T4_10.l.v).add T5_6.r.v) T1_1.l T2_8.l T3_7.r T4_10.l T5_6.r suffix4252 = some suffix5158 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_1.l T2_8.l T3_7.r T4_10.l T5_6.r suffix4253 = some suffix5158
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4698)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4434)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4385)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4319)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4286)
            · exact ok_root_7_10_6_b5_b0
            · exact ok_root_7_10_6_b5_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4352)
            · exact ok_root_7_10_6_b5_b2
            · exact ok_root_7_10_6_b5_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4414)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4413)
            · exact ok_root_7_10_6_b5_b4
            · exact ok_root_7_10_6_b5_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4433)
            · exact ok_root_7_10_6_b5_b6
            · exact ok_root_7_10_6_b5_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4566)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4500)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4467)
            · exact ok_root_7_10_6_b5_b8
            · exact ok_root_7_10_6_b5_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4533)
            · exact ok_root_7_10_6_b5_b10
            · exact ok_root_7_10_6_b5_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4632)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4599)
            · exact ok_root_7_10_6_b5_b12
            · exact ok_root_7_10_6_b5_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4665)
            · exact ok_root_7_10_6_b5_b14
            · exact ok_root_7_10_6_b5_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4897)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4819)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4764)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4731)
            · exact ok_root_7_10_6_b5_b16
            · exact ok_root_7_10_6_b5_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4790)
            · exact ok_root_7_10_6_b5_b18
            · exact ok_root_7_10_6_b5_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4872)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4846)
            · exact ok_root_7_10_6_b5_b20
            · exact ok_root_7_10_6_b5_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4880)
            · exact ok_root_7_10_6_b5_b22
            · exact ok_root_7_10_6_b5_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5029)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4963)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4930)
            · exact ok_root_7_10_6_b5_b24
            · exact ok_root_7_10_6_b5_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4996)
            · exact ok_root_7_10_6_b5_b26
            · exact ok_root_7_10_6_b5_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5095)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5062)
            · exact ok_root_7_10_6_b5_b28
            · exact ok_root_7_10_6_b5_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5125)
            · exact ok_root_7_10_6_b5_b30
            · exact ok_root_7_10_6_b5_b31

private theorem ok_root_7_10_6_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_8.l.v).add T3_7.r.v).add T4_10.r.v).add T5_6.l.v) T1_1.l T2_8.l T3_7.r T4_10.r T5_6.l suffix5158 = some suffix5171 := by decide +kernel

private theorem ok_root_7_10_6_b7_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.l.l.v).add T3_7.r.l.v).add T4_10.r.l.v).add T5_6.r.l.v) T1_1.l.l T2_8.l.l T3_7.r.l T4_10.r.l T5_6.r.l suffix5172 = some suffix5183 := by decide +kernel

private theorem ok_root_7_10_6_b7_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.l.l.v).add T3_7.r.l.v).add T4_10.r.l.v).add T5_6.r.r.v) T1_1.l.l T2_8.l.l T3_7.r.l T4_10.r.l T5_6.r.r suffix5183 = some suffix5199 := by decide +kernel

private theorem ok_root_7_10_6_b7_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.l.l.v).add T3_7.r.l.v).add T4_10.r.r.v).add T5_6.r.l.v) T1_1.l.l T2_8.l.l T3_7.r.l T4_10.r.r T5_6.r.l suffix5199 = some suffix5199 := by decide +kernel

private theorem ok_root_7_10_6_b7_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.l.l.v).add T3_7.r.l.v).add T4_10.r.r.v).add T5_6.r.r.v) T1_1.l.l T2_8.l.l T3_7.r.l T4_10.r.r T5_6.r.r suffix5199 = some suffix5200 := by decide +kernel

private theorem ok_root_7_10_6_b7_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.l.l.v).add T3_7.r.r.v).add T4_10.r.l.v).add T5_6.r.l.v) T1_1.l.l T2_8.l.l T3_7.r.r T4_10.r.l T5_6.r.l suffix5200 = some suffix5201 := by decide +kernel

private theorem ok_root_7_10_6_b7_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.l.l.v).add T3_7.r.r.v).add T4_10.r.l.v).add T5_6.r.r.v) T1_1.l.l T2_8.l.l T3_7.r.r T4_10.r.l T5_6.r.r suffix5201 = some suffix5202 := by decide +kernel

private theorem ok_root_7_10_6_b7_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.l.l.v).add T3_7.r.r.v).add T4_10.r.r.v).add T5_6.r.l.v) T1_1.l.l T2_8.l.l T3_7.r.r T4_10.r.r T5_6.r.l suffix5202 = some suffix5202 := by decide +kernel

private theorem ok_root_7_10_6_b7_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.l.l.v).add T3_7.r.r.v).add T4_10.r.r.v).add T5_6.r.r.v) T1_1.l.l T2_8.l.l T3_7.r.r T4_10.r.r T5_6.r.r suffix5202 = some suffix5202 := by decide +kernel

private theorem ok_root_7_10_6_b7_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.l.r.v).add T3_7.r.l.v).add T4_10.r.l.v).add T5_6.r.l.v) T1_1.l.l T2_8.l.r T3_7.r.l T4_10.r.l T5_6.r.l suffix5202 = some suffix5232 := by decide +kernel

private theorem ok_root_7_10_6_b7_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.l.r.v).add T3_7.r.l.v).add T4_10.r.l.v).add T5_6.r.r.v) T1_1.l.l T2_8.l.r T3_7.r.l T4_10.r.l T5_6.r.r suffix5232 = some suffix5265 := by decide +kernel

private theorem ok_root_7_10_6_b7_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.l.r.v).add T3_7.r.l.v).add T4_10.r.r.v).add T5_6.r.l.v) T1_1.l.l T2_8.l.r T3_7.r.l T4_10.r.r T5_6.r.l suffix5265 = some suffix5266 := by decide +kernel

private theorem ok_root_7_10_6_b7_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.l.r.v).add T3_7.r.l.v).add T4_10.r.r.v).add T5_6.r.r.v) T1_1.l.l T2_8.l.r T3_7.r.l T4_10.r.r T5_6.r.r suffix5266 = some suffix5277 := by decide +kernel

private theorem ok_root_7_10_6_b7_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.l.r.v).add T3_7.r.r.v).add T4_10.r.l.v).add T5_6.r.l.v) T1_1.l.l T2_8.l.r T3_7.r.r T4_10.r.l T5_6.r.l suffix5277 = some suffix5291 := by decide +kernel

private theorem ok_root_7_10_6_b7_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.l.r.v).add T3_7.r.r.v).add T4_10.r.l.v).add T5_6.r.r.v) T1_1.l.l T2_8.l.r T3_7.r.r T4_10.r.l T5_6.r.r suffix5291 = some suffix5319 := by decide +kernel

private theorem ok_root_7_10_6_b7_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.l.r.v).add T3_7.r.r.v).add T4_10.r.r.v).add T5_6.r.l.v) T1_1.l.l T2_8.l.r T3_7.r.r T4_10.r.r T5_6.r.l suffix5319 = some suffix5320 := by decide +kernel

private theorem ok_root_7_10_6_b7_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.l.r.v).add T3_7.r.r.v).add T4_10.r.r.v).add T5_6.r.r.v) T1_1.l.l T2_8.l.r T3_7.r.r T4_10.r.r T5_6.r.r suffix5320 = some suffix5323 := by decide +kernel

private theorem ok_root_7_10_6_b7_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_8.l.l.v).add T3_7.r.l.v).add T4_10.r.l.v).add T5_6.r.l.v) T1_1.l.r T2_8.l.l T3_7.r.l T4_10.r.l T5_6.r.l suffix5323 = some suffix5326 := by decide +kernel

private theorem ok_root_7_10_6_b7_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_8.l.l.v).add T3_7.r.l.v).add T4_10.r.l.v).add T5_6.r.r.v) T1_1.l.r T2_8.l.l T3_7.r.l T4_10.r.l T5_6.r.r suffix5326 = some suffix5335 := by decide +kernel

private theorem ok_root_7_10_6_b7_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_8.l.l.v).add T3_7.r.l.v).add T4_10.r.r.v).add T5_6.r.l.v) T1_1.l.r T2_8.l.l T3_7.r.l T4_10.r.r T5_6.r.l suffix5335 = some suffix5335 := by decide +kernel

private theorem ok_root_7_10_6_b7_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_8.l.l.v).add T3_7.r.l.v).add T4_10.r.r.v).add T5_6.r.r.v) T1_1.l.r T2_8.l.l T3_7.r.l T4_10.r.r T5_6.r.r suffix5335 = some suffix5335 := by decide +kernel

private theorem ok_root_7_10_6_b7_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_8.l.l.v).add T3_7.r.r.v).add T4_10.r.l.v).add T5_6.r.l.v) T1_1.l.r T2_8.l.l T3_7.r.r T4_10.r.l T5_6.r.l suffix5335 = some suffix5336 := by decide +kernel

private theorem ok_root_7_10_6_b7_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_8.l.l.v).add T3_7.r.r.v).add T4_10.r.l.v).add T5_6.r.r.v) T1_1.l.r T2_8.l.l T3_7.r.r T4_10.r.l T5_6.r.r suffix5336 = some suffix5338 := by decide +kernel

private theorem ok_root_7_10_6_b7_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_8.l.l.v).add T3_7.r.r.v).add T4_10.r.r.v).add T5_6.r.l.v) T1_1.l.r T2_8.l.l T3_7.r.r T4_10.r.r T5_6.r.l suffix5338 = some suffix5338 := by decide +kernel

private theorem ok_root_7_10_6_b7_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_8.l.l.v).add T3_7.r.r.v).add T4_10.r.r.v).add T5_6.r.r.v) T1_1.l.r T2_8.l.l T3_7.r.r T4_10.r.r T5_6.r.r suffix5338 = some suffix5338 := by decide +kernel

private theorem ok_root_7_10_6_b7_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_8.l.r.v).add T3_7.r.l.v).add T4_10.r.l.v).add T5_6.r.l.v) T1_1.l.r T2_8.l.r T3_7.r.l T4_10.r.l T5_6.r.l suffix5338 = some suffix5359 := by decide +kernel

private theorem ok_root_7_10_6_b7_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_8.l.r.v).add T3_7.r.l.v).add T4_10.r.l.v).add T5_6.r.r.v) T1_1.l.r T2_8.l.r T3_7.r.l T4_10.r.l T5_6.r.r suffix5359 = some suffix5392 := by decide +kernel

private theorem ok_root_7_10_6_b7_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_8.l.r.v).add T3_7.r.l.v).add T4_10.r.r.v).add T5_6.r.l.v) T1_1.l.r T2_8.l.r T3_7.r.l T4_10.r.r T5_6.r.l suffix5392 = some suffix5393 := by decide +kernel

private theorem ok_root_7_10_6_b7_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_8.l.r.v).add T3_7.r.l.v).add T4_10.r.r.v).add T5_6.r.r.v) T1_1.l.r T2_8.l.r T3_7.r.l T4_10.r.r T5_6.r.r suffix5393 = some suffix5400 := by decide +kernel

private theorem ok_root_7_10_6_b7_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_8.l.r.v).add T3_7.r.r.v).add T4_10.r.l.v).add T5_6.r.l.v) T1_1.l.r T2_8.l.r T3_7.r.r T4_10.r.l T5_6.r.l suffix5400 = some suffix5408 := by decide +kernel

private theorem ok_root_7_10_6_b7_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_8.l.r.v).add T3_7.r.r.v).add T4_10.r.l.v).add T5_6.r.r.v) T1_1.l.r T2_8.l.r T3_7.r.r T4_10.r.l T5_6.r.r suffix5408 = some suffix5428 := by decide +kernel

private theorem ok_root_7_10_6_b7_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_8.l.r.v).add T3_7.r.r.v).add T4_10.r.r.v).add T5_6.r.l.v) T1_1.l.r T2_8.l.r T3_7.r.r T4_10.r.r T5_6.r.l suffix5428 = some suffix5428 := by decide +kernel

private theorem ok_root_7_10_6_b7_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_8.l.r.v).add T3_7.r.r.v).add T4_10.r.r.v).add T5_6.r.r.v) T1_1.l.r T2_8.l.r T3_7.r.r T4_10.r.r T5_6.r.r suffix5428 = some suffix5429 := by decide +kernel

private theorem ok_root_7_10_6_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_8.l.v).add T3_7.r.v).add T4_10.r.v).add T5_6.r.v) T1_1.l T2_8.l T3_7.r T4_10.r T5_6.r suffix5171 = some suffix5429 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_1.l T2_8.l T3_7.r T4_10.r T5_6.r suffix5172 = some suffix5429
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5323)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5202)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5200)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5199)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5183)
            · exact ok_root_7_10_6_b7_b0
            · exact ok_root_7_10_6_b7_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5199)
            · exact ok_root_7_10_6_b7_b2
            · exact ok_root_7_10_6_b7_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5202)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5201)
            · exact ok_root_7_10_6_b7_b4
            · exact ok_root_7_10_6_b7_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5202)
            · exact ok_root_7_10_6_b7_b6
            · exact ok_root_7_10_6_b7_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5277)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5265)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5232)
            · exact ok_root_7_10_6_b7_b8
            · exact ok_root_7_10_6_b7_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5266)
            · exact ok_root_7_10_6_b7_b10
            · exact ok_root_7_10_6_b7_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5319)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5291)
            · exact ok_root_7_10_6_b7_b12
            · exact ok_root_7_10_6_b7_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5320)
            · exact ok_root_7_10_6_b7_b14
            · exact ok_root_7_10_6_b7_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5338)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5335)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5335)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5326)
            · exact ok_root_7_10_6_b7_b16
            · exact ok_root_7_10_6_b7_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5335)
            · exact ok_root_7_10_6_b7_b18
            · exact ok_root_7_10_6_b7_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5338)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5336)
            · exact ok_root_7_10_6_b7_b20
            · exact ok_root_7_10_6_b7_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5338)
            · exact ok_root_7_10_6_b7_b22
            · exact ok_root_7_10_6_b7_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5400)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5392)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5359)
            · exact ok_root_7_10_6_b7_b24
            · exact ok_root_7_10_6_b7_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5393)
            · exact ok_root_7_10_6_b7_b26
            · exact ok_root_7_10_6_b7_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5428)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5408)
            · exact ok_root_7_10_6_b7_b28
            · exact ok_root_7_10_6_b7_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5428)
            · exact ok_root_7_10_6_b7_b30
            · exact ok_root_7_10_6_b7_b31

private theorem ok_root_7_10_6_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_8.r.v).add T3_7.l.v).add T4_10.l.v).add T5_6.l.v) T1_1.l T2_8.r T3_7.l T4_10.l T5_6.l suffix5429 = some suffix5436 := by decide +kernel

private theorem ok_root_7_10_6_b9_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.r.l.v).add T3_7.l.l.v).add T4_10.l.l.v).add T5_6.r.l.v) T1_1.l.l T2_8.r.l T3_7.l.l T4_10.l.l T5_6.r.l suffix5437 = some suffix5438 := by decide +kernel

private theorem ok_root_7_10_6_b9_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.r.l.v).add T3_7.l.l.v).add T4_10.l.l.v).add T5_6.r.r.v) T1_1.l.l T2_8.r.l T3_7.l.l T4_10.l.l T5_6.r.r suffix5438 = some suffix5439 := by decide +kernel

private theorem ok_root_7_10_6_b9_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.r.l.v).add T3_7.l.l.v).add T4_10.l.r.v).add T5_6.r.l.v) T1_1.l.l T2_8.r.l T3_7.l.l T4_10.l.r T5_6.r.l suffix5439 = some suffix5440 := by decide +kernel

private theorem ok_root_7_10_6_b9_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.r.l.v).add T3_7.l.l.v).add T4_10.l.r.v).add T5_6.r.r.v) T1_1.l.l T2_8.r.l T3_7.l.l T4_10.l.r T5_6.r.r suffix5440 = some suffix5441 := by decide +kernel

private theorem ok_root_7_10_6_b9_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.r.l.v).add T3_7.l.r.v).add T4_10.l.l.v).add T5_6.r.l.v) T1_1.l.l T2_8.r.l T3_7.l.r T4_10.l.l T5_6.r.l suffix5441 = some suffix5474 := by decide +kernel

private theorem ok_root_7_10_6_b9_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.r.l.v).add T3_7.l.r.v).add T4_10.l.l.v).add T5_6.r.r.v) T1_1.l.l T2_8.r.l T3_7.l.r T4_10.l.l T5_6.r.r suffix5474 = some suffix5507 := by decide +kernel

private theorem ok_root_7_10_6_b9_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.r.l.v).add T3_7.l.r.v).add T4_10.l.r.v).add T5_6.r.l.v) T1_1.l.l T2_8.r.l T3_7.l.r T4_10.l.r T5_6.r.l suffix5507 = some suffix5540 := by decide +kernel

private theorem ok_root_7_10_6_b9_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.r.l.v).add T3_7.l.r.v).add T4_10.l.r.v).add T5_6.r.r.v) T1_1.l.l T2_8.r.l T3_7.l.r T4_10.l.r T5_6.r.r suffix5540 = some suffix5573 := by decide +kernel

private theorem ok_root_7_10_6_b9_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.r.r.v).add T3_7.l.l.v).add T4_10.l.l.v).add T5_6.r.l.v) T1_1.l.l T2_8.r.r T3_7.l.l T4_10.l.l T5_6.r.l suffix5573 = some suffix5574 := by decide +kernel

private theorem ok_root_7_10_6_b9_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.r.r.v).add T3_7.l.l.v).add T4_10.l.l.v).add T5_6.r.r.v) T1_1.l.l T2_8.r.r T3_7.l.l T4_10.l.l T5_6.r.r suffix5574 = some suffix5575 := by decide +kernel

private theorem ok_root_7_10_6_b9_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.r.r.v).add T3_7.l.l.v).add T4_10.l.r.v).add T5_6.r.l.v) T1_1.l.l T2_8.r.r T3_7.l.l T4_10.l.r T5_6.r.l suffix5575 = some suffix5576 := by decide +kernel

private theorem ok_root_7_10_6_b9_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.r.r.v).add T3_7.l.l.v).add T4_10.l.r.v).add T5_6.r.r.v) T1_1.l.l T2_8.r.r T3_7.l.l T4_10.l.r T5_6.r.r suffix5576 = some suffix5577 := by decide +kernel

private theorem ok_root_7_10_6_b9_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.r.r.v).add T3_7.l.r.v).add T4_10.l.l.v).add T5_6.r.l.v) T1_1.l.l T2_8.r.r T3_7.l.r T4_10.l.l T5_6.r.l suffix5577 = some suffix5578 := by decide +kernel

private theorem ok_root_7_10_6_b9_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.r.r.v).add T3_7.l.r.v).add T4_10.l.l.v).add T5_6.r.r.v) T1_1.l.l T2_8.r.r T3_7.l.r T4_10.l.l T5_6.r.r suffix5578 = some suffix5609 := by decide +kernel

private theorem ok_root_7_10_6_b9_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.r.r.v).add T3_7.l.r.v).add T4_10.l.r.v).add T5_6.r.l.v) T1_1.l.l T2_8.r.r T3_7.l.r T4_10.l.r T5_6.r.l suffix5609 = some suffix5610 := by decide +kernel

private theorem ok_root_7_10_6_b9_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.r.r.v).add T3_7.l.r.v).add T4_10.l.r.v).add T5_6.r.r.v) T1_1.l.l T2_8.r.r T3_7.l.r T4_10.l.r T5_6.r.r suffix5610 = some suffix5643 := by decide +kernel

private theorem ok_root_7_10_6_b9_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_8.r.l.v).add T3_7.l.l.v).add T4_10.l.l.v).add T5_6.r.l.v) T1_1.l.r T2_8.r.l T3_7.l.l T4_10.l.l T5_6.r.l suffix5643 = some suffix5644 := by decide +kernel

private theorem ok_root_7_10_6_b9_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_8.r.l.v).add T3_7.l.l.v).add T4_10.l.l.v).add T5_6.r.r.v) T1_1.l.r T2_8.r.l T3_7.l.l T4_10.l.l T5_6.r.r suffix5644 = some suffix5645 := by decide +kernel

private theorem ok_root_7_10_6_b9_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_8.r.l.v).add T3_7.l.l.v).add T4_10.l.r.v).add T5_6.r.l.v) T1_1.l.r T2_8.r.l T3_7.l.l T4_10.l.r T5_6.r.l suffix5645 = some suffix5646 := by decide +kernel

private theorem ok_root_7_10_6_b9_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_8.r.l.v).add T3_7.l.l.v).add T4_10.l.r.v).add T5_6.r.r.v) T1_1.l.r T2_8.r.l T3_7.l.l T4_10.l.r T5_6.r.r suffix5646 = some suffix5647 := by decide +kernel

private theorem ok_root_7_10_6_b9_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_8.r.l.v).add T3_7.l.r.v).add T4_10.l.l.v).add T5_6.r.l.v) T1_1.l.r T2_8.r.l T3_7.l.r T4_10.l.l T5_6.r.l suffix5647 = some suffix5678 := by decide +kernel

private theorem ok_root_7_10_6_b9_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_8.r.l.v).add T3_7.l.r.v).add T4_10.l.l.v).add T5_6.r.r.v) T1_1.l.r T2_8.r.l T3_7.l.r T4_10.l.l T5_6.r.r suffix5678 = some suffix5711 := by decide +kernel

private theorem ok_root_7_10_6_b9_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_8.r.l.v).add T3_7.l.r.v).add T4_10.l.r.v).add T5_6.r.l.v) T1_1.l.r T2_8.r.l T3_7.l.r T4_10.l.r T5_6.r.l suffix5711 = some suffix5739 := by decide +kernel

private theorem ok_root_7_10_6_b9_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_8.r.l.v).add T3_7.l.r.v).add T4_10.l.r.v).add T5_6.r.r.v) T1_1.l.r T2_8.r.l T3_7.l.r T4_10.l.r T5_6.r.r suffix5739 = some suffix5772 := by decide +kernel

private theorem ok_root_7_10_6_b9_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_8.r.r.v).add T3_7.l.l.v).add T4_10.l.l.v).add T5_6.r.l.v) T1_1.l.r T2_8.r.r T3_7.l.l T4_10.l.l T5_6.r.l suffix5772 = some suffix5772 := by decide +kernel

private theorem ok_root_7_10_6_b9_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_8.r.r.v).add T3_7.l.l.v).add T4_10.l.l.v).add T5_6.r.r.v) T1_1.l.r T2_8.r.r T3_7.l.l T4_10.l.l T5_6.r.r suffix5772 = some suffix5773 := by decide +kernel

private theorem ok_root_7_10_6_b9_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_8.r.r.v).add T3_7.l.l.v).add T4_10.l.r.v).add T5_6.r.l.v) T1_1.l.r T2_8.r.r T3_7.l.l T4_10.l.r T5_6.r.l suffix5773 = some suffix5773 := by decide +kernel

private theorem ok_root_7_10_6_b9_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_8.r.r.v).add T3_7.l.l.v).add T4_10.l.r.v).add T5_6.r.r.v) T1_1.l.r T2_8.r.r T3_7.l.l T4_10.l.r T5_6.r.r suffix5773 = some suffix5774 := by decide +kernel

private theorem ok_root_7_10_6_b9_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_8.r.r.v).add T3_7.l.r.v).add T4_10.l.l.v).add T5_6.r.l.v) T1_1.l.r T2_8.r.r T3_7.l.r T4_10.l.l T5_6.r.l suffix5774 = some suffix5775 := by decide +kernel

private theorem ok_root_7_10_6_b9_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_8.r.r.v).add T3_7.l.r.v).add T4_10.l.l.v).add T5_6.r.r.v) T1_1.l.r T2_8.r.r T3_7.l.r T4_10.l.l T5_6.r.r suffix5775 = some suffix5805 := by decide +kernel

private theorem ok_root_7_10_6_b9_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_8.r.r.v).add T3_7.l.r.v).add T4_10.l.r.v).add T5_6.r.l.v) T1_1.l.r T2_8.r.r T3_7.l.r T4_10.l.r T5_6.r.l suffix5805 = some suffix5806 := by decide +kernel

private theorem ok_root_7_10_6_b9_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_8.r.r.v).add T3_7.l.r.v).add T4_10.l.r.v).add T5_6.r.r.v) T1_1.l.r T2_8.r.r T3_7.l.r T4_10.l.r T5_6.r.r suffix5806 = some suffix5837 := by decide +kernel

private theorem ok_root_7_10_6_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_8.r.v).add T3_7.l.v).add T4_10.l.v).add T5_6.r.v) T1_1.l T2_8.r T3_7.l T4_10.l T5_6.r suffix5436 = some suffix5837 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_1.l T2_8.r T3_7.l T4_10.l T5_6.r suffix5437 = some suffix5837
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5643)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5573)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5441)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5439)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5438)
            · exact ok_root_7_10_6_b9_b0
            · exact ok_root_7_10_6_b9_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5440)
            · exact ok_root_7_10_6_b9_b2
            · exact ok_root_7_10_6_b9_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5507)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5474)
            · exact ok_root_7_10_6_b9_b4
            · exact ok_root_7_10_6_b9_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5540)
            · exact ok_root_7_10_6_b9_b6
            · exact ok_root_7_10_6_b9_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5577)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5575)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5574)
            · exact ok_root_7_10_6_b9_b8
            · exact ok_root_7_10_6_b9_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5576)
            · exact ok_root_7_10_6_b9_b10
            · exact ok_root_7_10_6_b9_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5609)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5578)
            · exact ok_root_7_10_6_b9_b12
            · exact ok_root_7_10_6_b9_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5610)
            · exact ok_root_7_10_6_b9_b14
            · exact ok_root_7_10_6_b9_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5772)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5647)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5645)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5644)
            · exact ok_root_7_10_6_b9_b16
            · exact ok_root_7_10_6_b9_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5646)
            · exact ok_root_7_10_6_b9_b18
            · exact ok_root_7_10_6_b9_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5711)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5678)
            · exact ok_root_7_10_6_b9_b20
            · exact ok_root_7_10_6_b9_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5739)
            · exact ok_root_7_10_6_b9_b22
            · exact ok_root_7_10_6_b9_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5774)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5773)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5772)
            · exact ok_root_7_10_6_b9_b24
            · exact ok_root_7_10_6_b9_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5773)
            · exact ok_root_7_10_6_b9_b26
            · exact ok_root_7_10_6_b9_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5805)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5775)
            · exact ok_root_7_10_6_b9_b28
            · exact ok_root_7_10_6_b9_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5806)
            · exact ok_root_7_10_6_b9_b30
            · exact ok_root_7_10_6_b9_b31

private theorem ok_root_7_10_6_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_8.r.v).add T3_7.l.v).add T4_10.r.v).add T5_6.l.v) T1_1.l T2_8.r T3_7.l T4_10.r T5_6.l suffix5837 = some suffix5838 := by decide +kernel

private theorem ok_root_7_10_6_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_8.r.v).add T3_7.l.v).add T4_10.r.v).add T5_6.r.v) T1_1.l T2_8.r T3_7.l T4_10.r T5_6.r suffix5838 = some suffix5987 := by decide +kernel

private theorem ok_root_7_10_6_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_8.r.v).add T3_7.r.v).add T4_10.l.v).add T5_6.l.v) T1_1.l T2_8.r T3_7.r T4_10.l T5_6.l suffix5987 = some suffix5996 := by decide +kernel

private theorem ok_root_7_10_6_b13_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.r.l.v).add T3_7.r.l.v).add T4_10.l.l.v).add T5_6.r.l.v) T1_1.l.l T2_8.r.l T3_7.r.l T4_10.l.l T5_6.r.l suffix5997 = some suffix6030 := by decide +kernel

private theorem ok_root_7_10_6_b13_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.r.l.v).add T3_7.r.l.v).add T4_10.l.l.v).add T5_6.r.r.v) T1_1.l.l T2_8.r.l T3_7.r.l T4_10.l.l T5_6.r.r suffix6030 = some suffix6063 := by decide +kernel

private theorem ok_root_7_10_6_b13_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.r.l.v).add T3_7.r.l.v).add T4_10.l.r.v).add T5_6.r.l.v) T1_1.l.l T2_8.r.l T3_7.r.l T4_10.l.r T5_6.r.l suffix6063 = some suffix6096 := by decide +kernel

private theorem ok_root_7_10_6_b13_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.r.l.v).add T3_7.r.l.v).add T4_10.l.r.v).add T5_6.r.r.v) T1_1.l.l T2_8.r.l T3_7.r.l T4_10.l.r T5_6.r.r suffix6096 = some suffix6129 := by decide +kernel

private theorem ok_root_7_10_6_b13_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.r.l.v).add T3_7.r.r.v).add T4_10.l.l.v).add T5_6.r.l.v) T1_1.l.l T2_8.r.l T3_7.r.r T4_10.l.l T5_6.r.l suffix6129 = some suffix6130 := by decide +kernel

private theorem ok_root_7_10_6_b13_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.r.l.v).add T3_7.r.r.v).add T4_10.l.l.v).add T5_6.r.r.v) T1_1.l.l T2_8.r.l T3_7.r.r T4_10.l.l T5_6.r.r suffix6130 = some suffix6163 := by decide +kernel

private theorem ok_root_7_10_6_b13_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.r.l.v).add T3_7.r.r.v).add T4_10.l.r.v).add T5_6.r.l.v) T1_1.l.l T2_8.r.l T3_7.r.r T4_10.l.r T5_6.r.l suffix6163 = some suffix6164 := by decide +kernel

private theorem ok_root_7_10_6_b13_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.r.l.v).add T3_7.r.r.v).add T4_10.l.r.v).add T5_6.r.r.v) T1_1.l.l T2_8.r.l T3_7.r.r T4_10.l.r T5_6.r.r suffix6164 = some suffix6197 := by decide +kernel

private theorem ok_root_7_10_6_b13_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.r.r.v).add T3_7.r.l.v).add T4_10.l.l.v).add T5_6.r.l.v) T1_1.l.l T2_8.r.r T3_7.r.l T4_10.l.l T5_6.r.l suffix6197 = some suffix6198 := by decide +kernel

private theorem ok_root_7_10_6_b13_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.r.r.v).add T3_7.r.l.v).add T4_10.l.l.v).add T5_6.r.r.v) T1_1.l.l T2_8.r.r T3_7.r.l T4_10.l.l T5_6.r.r suffix6198 = some suffix6230 := by decide +kernel

private theorem ok_root_7_10_6_b13_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.r.r.v).add T3_7.r.l.v).add T4_10.l.r.v).add T5_6.r.l.v) T1_1.l.l T2_8.r.r T3_7.r.l T4_10.l.r T5_6.r.l suffix6230 = some suffix6231 := by decide +kernel

private theorem ok_root_7_10_6_b13_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.r.r.v).add T3_7.r.l.v).add T4_10.l.r.v).add T5_6.r.r.v) T1_1.l.l T2_8.r.r T3_7.r.l T4_10.l.r T5_6.r.r suffix6231 = some suffix6264 := by decide +kernel

private theorem ok_root_7_10_6_b13_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.r.r.v).add T3_7.r.r.v).add T4_10.l.l.v).add T5_6.r.l.v) T1_1.l.l T2_8.r.r T3_7.r.r T4_10.l.l T5_6.r.l suffix6264 = some suffix6265 := by decide +kernel

private theorem ok_root_7_10_6_b13_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.r.r.v).add T3_7.r.r.v).add T4_10.l.l.v).add T5_6.r.r.v) T1_1.l.l T2_8.r.r T3_7.r.r T4_10.l.l T5_6.r.r suffix6265 = some suffix6266 := by decide +kernel

private theorem ok_root_7_10_6_b13_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.r.r.v).add T3_7.r.r.v).add T4_10.l.r.v).add T5_6.r.l.v) T1_1.l.l T2_8.r.r T3_7.r.r T4_10.l.r T5_6.r.l suffix6266 = some suffix6267 := by decide +kernel

private theorem ok_root_7_10_6_b13_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.r.r.v).add T3_7.r.r.v).add T4_10.l.r.v).add T5_6.r.r.v) T1_1.l.l T2_8.r.r T3_7.r.r T4_10.l.r T5_6.r.r suffix6267 = some suffix6268 := by decide +kernel

private theorem ok_root_7_10_6_b13_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_8.r.l.v).add T3_7.r.l.v).add T4_10.l.l.v).add T5_6.r.l.v) T1_1.l.r T2_8.r.l T3_7.r.l T4_10.l.l T5_6.r.l suffix6268 = some suffix6301 := by decide +kernel

private theorem ok_root_7_10_6_b13_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_8.r.l.v).add T3_7.r.l.v).add T4_10.l.l.v).add T5_6.r.r.v) T1_1.l.r T2_8.r.l T3_7.r.l T4_10.l.l T5_6.r.r suffix6301 = some suffix6334 := by decide +kernel

private theorem ok_root_7_10_6_b13_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_8.r.l.v).add T3_7.r.l.v).add T4_10.l.r.v).add T5_6.r.l.v) T1_1.l.r T2_8.r.l T3_7.r.l T4_10.l.r T5_6.r.l suffix6334 = some suffix6367 := by decide +kernel

private theorem ok_root_7_10_6_b13_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_8.r.l.v).add T3_7.r.l.v).add T4_10.l.r.v).add T5_6.r.r.v) T1_1.l.r T2_8.r.l T3_7.r.l T4_10.l.r T5_6.r.r suffix6367 = some suffix6400 := by decide +kernel

private theorem ok_root_7_10_6_b13_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_8.r.l.v).add T3_7.r.r.v).add T4_10.l.l.v).add T5_6.r.l.v) T1_1.l.r T2_8.r.l T3_7.r.r T4_10.l.l T5_6.r.l suffix6400 = some suffix6428 := by decide +kernel

private theorem ok_root_7_10_6_b13_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_8.r.l.v).add T3_7.r.r.v).add T4_10.l.l.v).add T5_6.r.r.v) T1_1.l.r T2_8.r.l T3_7.r.r T4_10.l.l T5_6.r.r suffix6428 = some suffix6461 := by decide +kernel

private theorem ok_root_7_10_6_b13_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_8.r.l.v).add T3_7.r.r.v).add T4_10.l.r.v).add T5_6.r.l.v) T1_1.l.r T2_8.r.l T3_7.r.r T4_10.l.r T5_6.r.l suffix6461 = some suffix6491 := by decide +kernel

private theorem ok_root_7_10_6_b13_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_8.r.l.v).add T3_7.r.r.v).add T4_10.l.r.v).add T5_6.r.r.v) T1_1.l.r T2_8.r.l T3_7.r.r T4_10.l.r T5_6.r.r suffix6491 = some suffix6524 := by decide +kernel

private theorem ok_root_7_10_6_b13_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_8.r.r.v).add T3_7.r.l.v).add T4_10.l.l.v).add T5_6.r.l.v) T1_1.l.r T2_8.r.r T3_7.r.l T4_10.l.l T5_6.r.l suffix6524 = some suffix6525 := by decide +kernel

private theorem ok_root_7_10_6_b13_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_8.r.r.v).add T3_7.r.l.v).add T4_10.l.l.v).add T5_6.r.r.v) T1_1.l.r T2_8.r.r T3_7.r.l T4_10.l.l T5_6.r.r suffix6525 = some suffix6558 := by decide +kernel

private theorem ok_root_7_10_6_b13_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_8.r.r.v).add T3_7.r.l.v).add T4_10.l.r.v).add T5_6.r.l.v) T1_1.l.r T2_8.r.r T3_7.r.l T4_10.l.r T5_6.r.l suffix6558 = some suffix6559 := by decide +kernel

private theorem ok_root_7_10_6_b13_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_8.r.r.v).add T3_7.r.l.v).add T4_10.l.r.v).add T5_6.r.r.v) T1_1.l.r T2_8.r.r T3_7.r.l T4_10.l.r T5_6.r.r suffix6559 = some suffix6592 := by decide +kernel

private theorem ok_root_7_10_6_b13_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_8.r.r.v).add T3_7.r.r.v).add T4_10.l.l.v).add T5_6.r.l.v) T1_1.l.r T2_8.r.r T3_7.r.r T4_10.l.l T5_6.r.l suffix6592 = some suffix6593 := by decide +kernel

private theorem ok_root_7_10_6_b13_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_8.r.r.v).add T3_7.r.r.v).add T4_10.l.l.v).add T5_6.r.r.v) T1_1.l.r T2_8.r.r T3_7.r.r T4_10.l.l T5_6.r.r suffix6593 = some suffix6594 := by decide +kernel

private theorem ok_root_7_10_6_b13_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_8.r.r.v).add T3_7.r.r.v).add T4_10.l.r.v).add T5_6.r.l.v) T1_1.l.r T2_8.r.r T3_7.r.r T4_10.l.r T5_6.r.l suffix6594 = some suffix6595 := by decide +kernel

private theorem ok_root_7_10_6_b13_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_8.r.r.v).add T3_7.r.r.v).add T4_10.l.r.v).add T5_6.r.r.v) T1_1.l.r T2_8.r.r T3_7.r.r T4_10.l.r T5_6.r.r suffix6595 = some suffix6596 := by decide +kernel

private theorem ok_root_7_10_6_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_8.r.v).add T3_7.r.v).add T4_10.l.v).add T5_6.r.v) T1_1.l T2_8.r T3_7.r T4_10.l T5_6.r suffix5996 = some suffix6596 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_1.l T2_8.r T3_7.r T4_10.l T5_6.r suffix5997 = some suffix6596
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6268)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6197)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6129)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6063)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6030)
            · exact ok_root_7_10_6_b13_b0
            · exact ok_root_7_10_6_b13_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6096)
            · exact ok_root_7_10_6_b13_b2
            · exact ok_root_7_10_6_b13_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6163)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6130)
            · exact ok_root_7_10_6_b13_b4
            · exact ok_root_7_10_6_b13_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6164)
            · exact ok_root_7_10_6_b13_b6
            · exact ok_root_7_10_6_b13_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6264)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6230)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6198)
            · exact ok_root_7_10_6_b13_b8
            · exact ok_root_7_10_6_b13_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6231)
            · exact ok_root_7_10_6_b13_b10
            · exact ok_root_7_10_6_b13_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6266)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6265)
            · exact ok_root_7_10_6_b13_b12
            · exact ok_root_7_10_6_b13_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6267)
            · exact ok_root_7_10_6_b13_b14
            · exact ok_root_7_10_6_b13_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6524)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6400)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6334)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6301)
            · exact ok_root_7_10_6_b13_b16
            · exact ok_root_7_10_6_b13_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6367)
            · exact ok_root_7_10_6_b13_b18
            · exact ok_root_7_10_6_b13_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6461)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6428)
            · exact ok_root_7_10_6_b13_b20
            · exact ok_root_7_10_6_b13_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6491)
            · exact ok_root_7_10_6_b13_b22
            · exact ok_root_7_10_6_b13_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6592)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6558)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6525)
            · exact ok_root_7_10_6_b13_b24
            · exact ok_root_7_10_6_b13_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6559)
            · exact ok_root_7_10_6_b13_b26
            · exact ok_root_7_10_6_b13_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6594)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6593)
            · exact ok_root_7_10_6_b13_b28
            · exact ok_root_7_10_6_b13_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6595)
            · exact ok_root_7_10_6_b13_b30
            · exact ok_root_7_10_6_b13_b31

private theorem ok_root_7_10_6_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_8.r.v).add T3_7.r.v).add T4_10.r.v).add T5_6.l.v) T1_1.l T2_8.r T3_7.r T4_10.r T5_6.l suffix6596 = some suffix6601 := by decide +kernel

private theorem ok_root_7_10_6_b15_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.r.l.v).add T3_7.r.l.v).add T4_10.r.l.v).add T5_6.r.l.v) T1_1.l.l T2_8.r.l T3_7.r.l T4_10.r.l T5_6.r.l suffix6602 = some suffix6631 := by decide +kernel

private theorem ok_root_7_10_6_b15_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.r.l.v).add T3_7.r.l.v).add T4_10.r.l.v).add T5_6.r.r.v) T1_1.l.l T2_8.r.l T3_7.r.l T4_10.r.l T5_6.r.r suffix6631 = some suffix6664 := by decide +kernel

private theorem ok_root_7_10_6_b15_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.r.l.v).add T3_7.r.l.v).add T4_10.r.r.v).add T5_6.r.l.v) T1_1.l.l T2_8.r.l T3_7.r.l T4_10.r.r T5_6.r.l suffix6664 = some suffix6665 := by decide +kernel

private theorem ok_root_7_10_6_b15_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.r.l.v).add T3_7.r.l.v).add T4_10.r.r.v).add T5_6.r.r.v) T1_1.l.l T2_8.r.l T3_7.r.l T4_10.r.r T5_6.r.r suffix6665 = some suffix6689 := by decide +kernel

private theorem ok_root_7_10_6_b15_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.r.l.v).add T3_7.r.r.v).add T4_10.r.l.v).add T5_6.r.l.v) T1_1.l.l T2_8.r.l T3_7.r.r T4_10.r.l T5_6.r.l suffix6689 = some suffix6690 := by decide +kernel

private theorem ok_root_7_10_6_b15_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.r.l.v).add T3_7.r.r.v).add T4_10.r.l.v).add T5_6.r.r.v) T1_1.l.l T2_8.r.l T3_7.r.r T4_10.r.l T5_6.r.r suffix6690 = some suffix6722 := by decide +kernel

private theorem ok_root_7_10_6_b15_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.r.l.v).add T3_7.r.r.v).add T4_10.r.r.v).add T5_6.r.l.v) T1_1.l.l T2_8.r.l T3_7.r.r T4_10.r.r T5_6.r.l suffix6722 = some suffix6723 := by decide +kernel

private theorem ok_root_7_10_6_b15_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.r.l.v).add T3_7.r.r.v).add T4_10.r.r.v).add T5_6.r.r.v) T1_1.l.l T2_8.r.l T3_7.r.r T4_10.r.r T5_6.r.r suffix6723 = some suffix6733 := by decide +kernel

private theorem ok_root_7_10_6_b15_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.r.r.v).add T3_7.r.l.v).add T4_10.r.l.v).add T5_6.r.l.v) T1_1.l.l T2_8.r.r T3_7.r.l T4_10.r.l T5_6.r.l suffix6733 = some suffix6734 := by decide +kernel

private theorem ok_root_7_10_6_b15_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.r.r.v).add T3_7.r.l.v).add T4_10.r.l.v).add T5_6.r.r.v) T1_1.l.l T2_8.r.r T3_7.r.l T4_10.r.l T5_6.r.r suffix6734 = some suffix6761 := by decide +kernel

private theorem ok_root_7_10_6_b15_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.r.r.v).add T3_7.r.l.v).add T4_10.r.r.v).add T5_6.r.l.v) T1_1.l.l T2_8.r.r T3_7.r.l T4_10.r.r T5_6.r.l suffix6761 = some suffix6762 := by decide +kernel

private theorem ok_root_7_10_6_b15_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.r.r.v).add T3_7.r.l.v).add T4_10.r.r.v).add T5_6.r.r.v) T1_1.l.l T2_8.r.r T3_7.r.l T4_10.r.r T5_6.r.r suffix6762 = some suffix6769 := by decide +kernel

private theorem ok_root_7_10_6_b15_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.r.r.v).add T3_7.r.r.v).add T4_10.r.l.v).add T5_6.r.l.v) T1_1.l.l T2_8.r.r T3_7.r.r T4_10.r.l T5_6.r.l suffix6769 = some suffix6770 := by decide +kernel

private theorem ok_root_7_10_6_b15_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.r.r.v).add T3_7.r.r.v).add T4_10.r.l.v).add T5_6.r.r.v) T1_1.l.l T2_8.r.r T3_7.r.r T4_10.r.l T5_6.r.r suffix6770 = some suffix6771 := by decide +kernel

private theorem ok_root_7_10_6_b15_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.r.r.v).add T3_7.r.r.v).add T4_10.r.r.v).add T5_6.r.l.v) T1_1.l.l T2_8.r.r T3_7.r.r T4_10.r.r T5_6.r.l suffix6771 = some suffix6771 := by decide +kernel

private theorem ok_root_7_10_6_b15_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.r.r.v).add T3_7.r.r.v).add T4_10.r.r.v).add T5_6.r.r.v) T1_1.l.l T2_8.r.r T3_7.r.r T4_10.r.r T5_6.r.r suffix6771 = some suffix6772 := by decide +kernel

private theorem ok_root_7_10_6_b15_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_8.r.l.v).add T3_7.r.l.v).add T4_10.r.l.v).add T5_6.r.l.v) T1_1.l.r T2_8.r.l T3_7.r.l T4_10.r.l T5_6.r.l suffix6772 = some suffix6795 := by decide +kernel

private theorem ok_root_7_10_6_b15_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_8.r.l.v).add T3_7.r.l.v).add T4_10.r.l.v).add T5_6.r.r.v) T1_1.l.r T2_8.r.l T3_7.r.l T4_10.r.l T5_6.r.r suffix6795 = some suffix6828 := by decide +kernel

private theorem ok_root_7_10_6_b15_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_8.r.l.v).add T3_7.r.l.v).add T4_10.r.r.v).add T5_6.r.l.v) T1_1.l.r T2_8.r.l T3_7.r.l T4_10.r.r T5_6.r.l suffix6828 = some suffix6829 := by decide +kernel

private theorem ok_root_7_10_6_b15_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_8.r.l.v).add T3_7.r.l.v).add T4_10.r.r.v).add T5_6.r.r.v) T1_1.l.r T2_8.r.l T3_7.r.l T4_10.r.r T5_6.r.r suffix6829 = some suffix6850 := by decide +kernel

private theorem ok_root_7_10_6_b15_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_8.r.l.v).add T3_7.r.r.v).add T4_10.r.l.v).add T5_6.r.l.v) T1_1.l.r T2_8.r.l T3_7.r.r T4_10.r.l T5_6.r.l suffix6850 = some suffix6851 := by decide +kernel

private theorem ok_root_7_10_6_b15_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_8.r.l.v).add T3_7.r.r.v).add T4_10.r.l.v).add T5_6.r.r.v) T1_1.l.r T2_8.r.l T3_7.r.r T4_10.r.l T5_6.r.r suffix6851 = some suffix6884 := by decide +kernel

private theorem ok_root_7_10_6_b15_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_8.r.l.v).add T3_7.r.r.v).add T4_10.r.r.v).add T5_6.r.l.v) T1_1.l.r T2_8.r.l T3_7.r.r T4_10.r.r T5_6.r.l suffix6884 = some suffix6885 := by decide +kernel

private theorem ok_root_7_10_6_b15_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_8.r.l.v).add T3_7.r.r.v).add T4_10.r.r.v).add T5_6.r.r.v) T1_1.l.r T2_8.r.l T3_7.r.r T4_10.r.r T5_6.r.r suffix6885 = some suffix6898 := by decide +kernel

private theorem ok_root_7_10_6_b15_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_8.r.r.v).add T3_7.r.l.v).add T4_10.r.l.v).add T5_6.r.l.v) T1_1.l.r T2_8.r.r T3_7.r.l T4_10.r.l T5_6.r.l suffix6898 = some suffix6899 := by decide +kernel

private theorem ok_root_7_10_6_b15_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_8.r.r.v).add T3_7.r.l.v).add T4_10.r.l.v).add T5_6.r.r.v) T1_1.l.r T2_8.r.r T3_7.r.l T4_10.r.l T5_6.r.r suffix6899 = some suffix6932 := by decide +kernel

private theorem ok_root_7_10_6_b15_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_8.r.r.v).add T3_7.r.l.v).add T4_10.r.r.v).add T5_6.r.l.v) T1_1.l.r T2_8.r.r T3_7.r.l T4_10.r.r T5_6.r.l suffix6932 = some suffix6933 := by decide +kernel

private theorem ok_root_7_10_6_b15_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_8.r.r.v).add T3_7.r.l.v).add T4_10.r.r.v).add T5_6.r.r.v) T1_1.l.r T2_8.r.r T3_7.r.l T4_10.r.r T5_6.r.r suffix6933 = some suffix6948 := by decide +kernel

private theorem ok_root_7_10_6_b15_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_8.r.r.v).add T3_7.r.r.v).add T4_10.r.l.v).add T5_6.r.l.v) T1_1.l.r T2_8.r.r T3_7.r.r T4_10.r.l T5_6.r.l suffix6948 = some suffix6949 := by decide +kernel

private theorem ok_root_7_10_6_b15_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_8.r.r.v).add T3_7.r.r.v).add T4_10.r.l.v).add T5_6.r.r.v) T1_1.l.r T2_8.r.r T3_7.r.r T4_10.r.l T5_6.r.r suffix6949 = some suffix6950 := by decide +kernel

private theorem ok_root_7_10_6_b15_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_8.r.r.v).add T3_7.r.r.v).add T4_10.r.r.v).add T5_6.r.l.v) T1_1.l.r T2_8.r.r T3_7.r.r T4_10.r.r T5_6.r.l suffix6950 = some suffix6951 := by decide +kernel

private theorem ok_root_7_10_6_b15_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_8.r.r.v).add T3_7.r.r.v).add T4_10.r.r.v).add T5_6.r.r.v) T1_1.l.r T2_8.r.r T3_7.r.r T4_10.r.r T5_6.r.r suffix6951 = some suffix6952 := by decide +kernel

private theorem ok_root_7_10_6_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_8.r.v).add T3_7.r.v).add T4_10.r.v).add T5_6.r.v) T1_1.l T2_8.r T3_7.r T4_10.r T5_6.r suffix6601 = some suffix6952 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_1.l T2_8.r T3_7.r T4_10.r T5_6.r suffix6602 = some suffix6952
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6772)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6733)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6689)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6664)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6631)
            · exact ok_root_7_10_6_b15_b0
            · exact ok_root_7_10_6_b15_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6665)
            · exact ok_root_7_10_6_b15_b2
            · exact ok_root_7_10_6_b15_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6722)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6690)
            · exact ok_root_7_10_6_b15_b4
            · exact ok_root_7_10_6_b15_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6723)
            · exact ok_root_7_10_6_b15_b6
            · exact ok_root_7_10_6_b15_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6769)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6761)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6734)
            · exact ok_root_7_10_6_b15_b8
            · exact ok_root_7_10_6_b15_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6762)
            · exact ok_root_7_10_6_b15_b10
            · exact ok_root_7_10_6_b15_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6771)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6770)
            · exact ok_root_7_10_6_b15_b12
            · exact ok_root_7_10_6_b15_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6771)
            · exact ok_root_7_10_6_b15_b14
            · exact ok_root_7_10_6_b15_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6898)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6850)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6828)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6795)
            · exact ok_root_7_10_6_b15_b16
            · exact ok_root_7_10_6_b15_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6829)
            · exact ok_root_7_10_6_b15_b18
            · exact ok_root_7_10_6_b15_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6884)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6851)
            · exact ok_root_7_10_6_b15_b20
            · exact ok_root_7_10_6_b15_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6885)
            · exact ok_root_7_10_6_b15_b22
            · exact ok_root_7_10_6_b15_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6948)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6932)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6899)
            · exact ok_root_7_10_6_b15_b24
            · exact ok_root_7_10_6_b15_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6933)
            · exact ok_root_7_10_6_b15_b26
            · exact ok_root_7_10_6_b15_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6950)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6949)
            · exact ok_root_7_10_6_b15_b28
            · exact ok_root_7_10_6_b15_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6951)
            · exact ok_root_7_10_6_b15_b30
            · exact ok_root_7_10_6_b15_b31

private theorem ok_root_7_10_6_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_8.l.v).add T3_7.l.v).add T4_10.l.v).add T5_6.l.v) T1_1.r T2_8.l T3_7.l T4_10.l T5_6.l suffix6952 = some suffix6955 := by decide +kernel

private theorem ok_root_7_10_6_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_8.l.v).add T3_7.l.v).add T4_10.l.v).add T5_6.r.v) T1_1.r T2_8.l T3_7.l T4_10.l T5_6.r suffix6955 = some suffix7075 := by decide +kernel

private theorem ok_root_7_10_6_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_8.l.v).add T3_7.l.v).add T4_10.r.v).add T5_6.l.v) T1_1.r T2_8.l T3_7.l T4_10.r T5_6.l suffix7075 = some suffix7075 := by decide +kernel

private theorem ok_root_7_10_6_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_8.l.v).add T3_7.l.v).add T4_10.r.v).add T5_6.r.v) T1_1.r T2_8.l T3_7.l T4_10.r T5_6.r suffix7075 = some suffix7084 := by decide +kernel

private theorem ok_root_7_10_6_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_8.l.v).add T3_7.r.v).add T4_10.l.v).add T5_6.l.v) T1_1.r T2_8.l T3_7.r T4_10.l T5_6.l suffix7084 = some suffix7091 := by decide +kernel

private theorem ok_root_7_10_6_b21_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_8.l.l.v).add T3_7.r.l.v).add T4_10.l.l.v).add T5_6.r.l.v) T1_1.r.l T2_8.l.l T3_7.r.l T4_10.l.l T5_6.r.l suffix7092 = some suffix7111 := by decide +kernel

private theorem ok_root_7_10_6_b21_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_8.l.l.v).add T3_7.r.l.v).add T4_10.l.l.v).add T5_6.r.r.v) T1_1.r.l T2_8.l.l T3_7.r.l T4_10.l.l T5_6.r.r suffix7111 = some suffix7136 := by decide +kernel

private theorem ok_root_7_10_6_b21_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_8.l.l.v).add T3_7.r.l.v).add T4_10.l.r.v).add T5_6.r.l.v) T1_1.r.l T2_8.l.l T3_7.r.l T4_10.l.r T5_6.r.l suffix7136 = some suffix7137 := by decide +kernel

private theorem ok_root_7_10_6_b21_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_8.l.l.v).add T3_7.r.l.v).add T4_10.l.r.v).add T5_6.r.r.v) T1_1.r.l T2_8.l.l T3_7.r.l T4_10.l.r T5_6.r.r suffix7137 = some suffix7138 := by decide +kernel

private theorem ok_root_7_10_6_b21_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_8.l.l.v).add T3_7.r.r.v).add T4_10.l.l.v).add T5_6.r.l.v) T1_1.r.l T2_8.l.l T3_7.r.r T4_10.l.l T5_6.r.l suffix7138 = some suffix7139 := by decide +kernel

private theorem ok_root_7_10_6_b21_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_8.l.l.v).add T3_7.r.r.v).add T4_10.l.l.v).add T5_6.r.r.v) T1_1.r.l T2_8.l.l T3_7.r.r T4_10.l.l T5_6.r.r suffix7139 = some suffix7140 := by decide +kernel

private theorem ok_root_7_10_6_b21_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_8.l.l.v).add T3_7.r.r.v).add T4_10.l.r.v).add T5_6.r.l.v) T1_1.r.l T2_8.l.l T3_7.r.r T4_10.l.r T5_6.r.l suffix7140 = some suffix7141 := by decide +kernel

private theorem ok_root_7_10_6_b21_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_8.l.l.v).add T3_7.r.r.v).add T4_10.l.r.v).add T5_6.r.r.v) T1_1.r.l T2_8.l.l T3_7.r.r T4_10.l.r T5_6.r.r suffix7141 = some suffix7142 := by decide +kernel

private theorem ok_root_7_10_6_b21_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_8.l.r.v).add T3_7.r.l.v).add T4_10.l.l.v).add T5_6.r.l.v) T1_1.r.l T2_8.l.r T3_7.r.l T4_10.l.l T5_6.r.l suffix7142 = some suffix7167 := by decide +kernel

private theorem ok_root_7_10_6_b21_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_8.l.r.v).add T3_7.r.l.v).add T4_10.l.l.v).add T5_6.r.r.v) T1_1.r.l T2_8.l.r T3_7.r.l T4_10.l.l T5_6.r.r suffix7167 = some suffix7200 := by decide +kernel

private theorem ok_root_7_10_6_b21_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_8.l.r.v).add T3_7.r.l.v).add T4_10.l.r.v).add T5_6.r.l.v) T1_1.r.l T2_8.l.r T3_7.r.l T4_10.l.r T5_6.r.l suffix7200 = some suffix7221 := by decide +kernel

private theorem ok_root_7_10_6_b21_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_8.l.r.v).add T3_7.r.l.v).add T4_10.l.r.v).add T5_6.r.r.v) T1_1.r.l T2_8.l.r T3_7.r.l T4_10.l.r T5_6.r.r suffix7221 = some suffix7254 := by decide +kernel

private theorem ok_root_7_10_6_b21_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_8.l.r.v).add T3_7.r.r.v).add T4_10.l.l.v).add T5_6.r.l.v) T1_1.r.l T2_8.l.r T3_7.r.r T4_10.l.l T5_6.r.l suffix7254 = some suffix7275 := by decide +kernel

private theorem ok_root_7_10_6_b21_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_8.l.r.v).add T3_7.r.r.v).add T4_10.l.l.v).add T5_6.r.r.v) T1_1.r.l T2_8.l.r T3_7.r.r T4_10.l.l T5_6.r.r suffix7275 = some suffix7308 := by decide +kernel

private theorem ok_root_7_10_6_b21_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_8.l.r.v).add T3_7.r.r.v).add T4_10.l.r.v).add T5_6.r.l.v) T1_1.r.l T2_8.l.r T3_7.r.r T4_10.l.r T5_6.r.l suffix7308 = some suffix7323 := by decide +kernel

private theorem ok_root_7_10_6_b21_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_8.l.r.v).add T3_7.r.r.v).add T4_10.l.r.v).add T5_6.r.r.v) T1_1.r.l T2_8.l.r T3_7.r.r T4_10.l.r T5_6.r.r suffix7323 = some suffix7355 := by decide +kernel

private theorem ok_root_7_10_6_b21_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_8.l.l.v).add T3_7.r.l.v).add T4_10.l.l.v).add T5_6.r.l.v) T1_1.r.r T2_8.l.l T3_7.r.l T4_10.l.l T5_6.r.l suffix7355 = some suffix7356 := by decide +kernel

private theorem ok_root_7_10_6_b21_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_8.l.l.v).add T3_7.r.l.v).add T4_10.l.l.v).add T5_6.r.r.v) T1_1.r.r T2_8.l.l T3_7.r.l T4_10.l.l T5_6.r.r suffix7356 = some suffix7357 := by decide +kernel

private theorem ok_root_7_10_6_b21_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_8.l.l.v).add T3_7.r.l.v).add T4_10.l.r.v).add T5_6.r.l.v) T1_1.r.r T2_8.l.l T3_7.r.l T4_10.l.r T5_6.r.l suffix7357 = some suffix7357 := by decide +kernel

private theorem ok_root_7_10_6_b21_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_8.l.l.v).add T3_7.r.l.v).add T4_10.l.r.v).add T5_6.r.r.v) T1_1.r.r T2_8.l.l T3_7.r.l T4_10.l.r T5_6.r.r suffix7357 = some suffix7357 := by decide +kernel

private theorem ok_root_7_10_6_b21_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_8.l.l.v).add T3_7.r.r.v).add T4_10.l.l.v).add T5_6.r.l.v) T1_1.r.r T2_8.l.l T3_7.r.r T4_10.l.l T5_6.r.l suffix7357 = some suffix7357 := by decide +kernel

private theorem ok_root_7_10_6_b21_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_8.l.l.v).add T3_7.r.r.v).add T4_10.l.l.v).add T5_6.r.r.v) T1_1.r.r T2_8.l.l T3_7.r.r T4_10.l.l T5_6.r.r suffix7357 = some suffix7358 := by decide +kernel

private theorem ok_root_7_10_6_b21_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_8.l.l.v).add T3_7.r.r.v).add T4_10.l.r.v).add T5_6.r.l.v) T1_1.r.r T2_8.l.l T3_7.r.r T4_10.l.r T5_6.r.l suffix7358 = some suffix7358 := by decide +kernel

private theorem ok_root_7_10_6_b21_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_8.l.l.v).add T3_7.r.r.v).add T4_10.l.r.v).add T5_6.r.r.v) T1_1.r.r T2_8.l.l T3_7.r.r T4_10.l.r T5_6.r.r suffix7358 = some suffix7358 := by decide +kernel

private theorem ok_root_7_10_6_b21_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_8.l.r.v).add T3_7.r.l.v).add T4_10.l.l.v).add T5_6.r.l.v) T1_1.r.r T2_8.l.r T3_7.r.l T4_10.l.l T5_6.r.l suffix7358 = some suffix7359 := by decide +kernel

private theorem ok_root_7_10_6_b21_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_8.l.r.v).add T3_7.r.l.v).add T4_10.l.l.v).add T5_6.r.r.v) T1_1.r.r T2_8.l.r T3_7.r.l T4_10.l.l T5_6.r.r suffix7359 = some suffix7360 := by decide +kernel

private theorem ok_root_7_10_6_b21_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_8.l.r.v).add T3_7.r.l.v).add T4_10.l.r.v).add T5_6.r.l.v) T1_1.r.r T2_8.l.r T3_7.r.l T4_10.l.r T5_6.r.l suffix7360 = some suffix7361 := by decide +kernel

private theorem ok_root_7_10_6_b21_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_8.l.r.v).add T3_7.r.l.v).add T4_10.l.r.v).add T5_6.r.r.v) T1_1.r.r T2_8.l.r T3_7.r.l T4_10.l.r T5_6.r.r suffix7361 = some suffix7362 := by decide +kernel

private theorem ok_root_7_10_6_b21_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_8.l.r.v).add T3_7.r.r.v).add T4_10.l.l.v).add T5_6.r.l.v) T1_1.r.r T2_8.l.r T3_7.r.r T4_10.l.l T5_6.r.l suffix7362 = some suffix7363 := by decide +kernel

private theorem ok_root_7_10_6_b21_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_8.l.r.v).add T3_7.r.r.v).add T4_10.l.l.v).add T5_6.r.r.v) T1_1.r.r T2_8.l.r T3_7.r.r T4_10.l.l T5_6.r.r suffix7363 = some suffix7364 := by decide +kernel

private theorem ok_root_7_10_6_b21_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_8.l.r.v).add T3_7.r.r.v).add T4_10.l.r.v).add T5_6.r.l.v) T1_1.r.r T2_8.l.r T3_7.r.r T4_10.l.r T5_6.r.l suffix7364 = some suffix7365 := by decide +kernel

private theorem ok_root_7_10_6_b21_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_8.l.r.v).add T3_7.r.r.v).add T4_10.l.r.v).add T5_6.r.r.v) T1_1.r.r T2_8.l.r T3_7.r.r T4_10.l.r T5_6.r.r suffix7365 = some suffix7366 := by decide +kernel

private theorem ok_root_7_10_6_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_8.l.v).add T3_7.r.v).add T4_10.l.v).add T5_6.r.v) T1_1.r T2_8.l T3_7.r T4_10.l T5_6.r suffix7091 = some suffix7366 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_1.r T2_8.l T3_7.r T4_10.l T5_6.r suffix7092 = some suffix7366
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7355)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7142)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7138)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7136)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7111)
            · exact ok_root_7_10_6_b21_b0
            · exact ok_root_7_10_6_b21_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7137)
            · exact ok_root_7_10_6_b21_b2
            · exact ok_root_7_10_6_b21_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7140)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7139)
            · exact ok_root_7_10_6_b21_b4
            · exact ok_root_7_10_6_b21_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7141)
            · exact ok_root_7_10_6_b21_b6
            · exact ok_root_7_10_6_b21_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7254)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7200)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7167)
            · exact ok_root_7_10_6_b21_b8
            · exact ok_root_7_10_6_b21_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7221)
            · exact ok_root_7_10_6_b21_b10
            · exact ok_root_7_10_6_b21_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7308)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7275)
            · exact ok_root_7_10_6_b21_b12
            · exact ok_root_7_10_6_b21_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7323)
            · exact ok_root_7_10_6_b21_b14
            · exact ok_root_7_10_6_b21_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7358)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7357)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7357)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7356)
            · exact ok_root_7_10_6_b21_b16
            · exact ok_root_7_10_6_b21_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7357)
            · exact ok_root_7_10_6_b21_b18
            · exact ok_root_7_10_6_b21_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7358)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7357)
            · exact ok_root_7_10_6_b21_b20
            · exact ok_root_7_10_6_b21_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7358)
            · exact ok_root_7_10_6_b21_b22
            · exact ok_root_7_10_6_b21_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7362)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7360)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7359)
            · exact ok_root_7_10_6_b21_b24
            · exact ok_root_7_10_6_b21_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7361)
            · exact ok_root_7_10_6_b21_b26
            · exact ok_root_7_10_6_b21_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7364)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7363)
            · exact ok_root_7_10_6_b21_b28
            · exact ok_root_7_10_6_b21_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7365)
            · exact ok_root_7_10_6_b21_b30
            · exact ok_root_7_10_6_b21_b31

private theorem ok_root_7_10_6_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_8.l.v).add T3_7.r.v).add T4_10.r.v).add T5_6.l.v) T1_1.r T2_8.l T3_7.r T4_10.r T5_6.l suffix7366 = some suffix7367 := by decide +kernel

private theorem ok_root_7_10_6_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_8.l.v).add T3_7.r.v).add T4_10.r.v).add T5_6.r.v) T1_1.r T2_8.l T3_7.r T4_10.r T5_6.r suffix7367 = some suffix7402 := by decide +kernel

private theorem ok_root_7_10_6_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_8.r.v).add T3_7.l.v).add T4_10.l.v).add T5_6.l.v) T1_1.r T2_8.r T3_7.l T4_10.l T5_6.l suffix7402 = some suffix7403 := by decide +kernel

private theorem ok_root_7_10_6_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_8.r.v).add T3_7.l.v).add T4_10.l.v).add T5_6.r.v) T1_1.r T2_8.r T3_7.l T4_10.l T5_6.r suffix7403 = some suffix7517 := by decide +kernel

private theorem ok_root_7_10_6_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_8.r.v).add T3_7.l.v).add T4_10.r.v).add T5_6.l.v) T1_1.r T2_8.r T3_7.l T4_10.r T5_6.l suffix7517 = some suffix7517 := by decide +kernel

private theorem ok_root_7_10_6_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_8.r.v).add T3_7.l.v).add T4_10.r.v).add T5_6.r.v) T1_1.r T2_8.r T3_7.l T4_10.r T5_6.r suffix7517 = some suffix7532 := by decide +kernel

private theorem ok_root_7_10_6_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_8.r.v).add T3_7.r.v).add T4_10.l.v).add T5_6.l.v) T1_1.r T2_8.r T3_7.r T4_10.l T5_6.l suffix7532 = some suffix7533 := by decide +kernel

private theorem ok_root_7_10_6_b29_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_8.r.l.v).add T3_7.r.l.v).add T4_10.l.l.v).add T5_6.r.l.v) T1_1.r.l T2_8.r.l T3_7.r.l T4_10.l.l T5_6.r.l suffix7534 = some suffix7554 := by decide +kernel

private theorem ok_root_7_10_6_b29_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_8.r.l.v).add T3_7.r.l.v).add T4_10.l.l.v).add T5_6.r.r.v) T1_1.r.l T2_8.r.l T3_7.r.l T4_10.l.l T5_6.r.r suffix7554 = some suffix7587 := by decide +kernel

private theorem ok_root_7_10_6_b29_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_8.r.l.v).add T3_7.r.l.v).add T4_10.l.r.v).add T5_6.r.l.v) T1_1.r.l T2_8.r.l T3_7.r.l T4_10.l.r T5_6.r.l suffix7587 = some suffix7606 := by decide +kernel

private theorem ok_root_7_10_6_b29_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_8.r.l.v).add T3_7.r.l.v).add T4_10.l.r.v).add T5_6.r.r.v) T1_1.r.l T2_8.r.l T3_7.r.l T4_10.l.r T5_6.r.r suffix7606 = some suffix7639 := by decide +kernel

private theorem ok_root_7_10_6_b29_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_8.r.l.v).add T3_7.r.r.v).add T4_10.l.l.v).add T5_6.r.l.v) T1_1.r.l T2_8.r.l T3_7.r.r T4_10.l.l T5_6.r.l suffix7639 = some suffix7640 := by decide +kernel

private theorem ok_root_7_10_6_b29_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_8.r.l.v).add T3_7.r.r.v).add T4_10.l.l.v).add T5_6.r.r.v) T1_1.r.l T2_8.r.l T3_7.r.r T4_10.l.l T5_6.r.r suffix7640 = some suffix7672 := by decide +kernel

private theorem ok_root_7_10_6_b29_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_8.r.l.v).add T3_7.r.r.v).add T4_10.l.r.v).add T5_6.r.l.v) T1_1.r.l T2_8.r.l T3_7.r.r T4_10.l.r T5_6.r.l suffix7672 = some suffix7673 := by decide +kernel

private theorem ok_root_7_10_6_b29_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_8.r.l.v).add T3_7.r.r.v).add T4_10.l.r.v).add T5_6.r.r.v) T1_1.r.l T2_8.r.l T3_7.r.r T4_10.l.r T5_6.r.r suffix7673 = some suffix7706 := by decide +kernel

private theorem ok_root_7_10_6_b29_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_8.r.r.v).add T3_7.r.l.v).add T4_10.l.l.v).add T5_6.r.l.v) T1_1.r.l T2_8.r.r T3_7.r.l T4_10.l.l T5_6.r.l suffix7706 = some suffix7707 := by decide +kernel

private theorem ok_root_7_10_6_b29_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_8.r.r.v).add T3_7.r.l.v).add T4_10.l.l.v).add T5_6.r.r.v) T1_1.r.l T2_8.r.r T3_7.r.l T4_10.l.l T5_6.r.r suffix7707 = some suffix7734 := by decide +kernel

private theorem ok_root_7_10_6_b29_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_8.r.r.v).add T3_7.r.l.v).add T4_10.l.r.v).add T5_6.r.l.v) T1_1.r.l T2_8.r.r T3_7.r.l T4_10.l.r T5_6.r.l suffix7734 = some suffix7735 := by decide +kernel

private theorem ok_root_7_10_6_b29_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_8.r.r.v).add T3_7.r.l.v).add T4_10.l.r.v).add T5_6.r.r.v) T1_1.r.l T2_8.r.r T3_7.r.l T4_10.l.r T5_6.r.r suffix7735 = some suffix7766 := by decide +kernel

private theorem ok_root_7_10_6_b29_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_8.r.r.v).add T3_7.r.r.v).add T4_10.l.l.v).add T5_6.r.l.v) T1_1.r.l T2_8.r.r T3_7.r.r T4_10.l.l T5_6.r.l suffix7766 = some suffix7767 := by decide +kernel

private theorem ok_root_7_10_6_b29_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_8.r.r.v).add T3_7.r.r.v).add T4_10.l.l.v).add T5_6.r.r.v) T1_1.r.l T2_8.r.r T3_7.r.r T4_10.l.l T5_6.r.r suffix7767 = some suffix7768 := by decide +kernel

private theorem ok_root_7_10_6_b29_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_8.r.r.v).add T3_7.r.r.v).add T4_10.l.r.v).add T5_6.r.l.v) T1_1.r.l T2_8.r.r T3_7.r.r T4_10.l.r T5_6.r.l suffix7768 = some suffix7769 := by decide +kernel

private theorem ok_root_7_10_6_b29_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_8.r.r.v).add T3_7.r.r.v).add T4_10.l.r.v).add T5_6.r.r.v) T1_1.r.l T2_8.r.r T3_7.r.r T4_10.l.r T5_6.r.r suffix7769 = some suffix7770 := by decide +kernel

private theorem ok_root_7_10_6_b29_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_8.r.l.v).add T3_7.r.l.v).add T4_10.l.l.v).add T5_6.r.l.v) T1_1.r.r T2_8.r.l T3_7.r.l T4_10.l.l T5_6.r.l suffix7770 = some suffix7771 := by decide +kernel

private theorem ok_root_7_10_6_b29_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_8.r.l.v).add T3_7.r.l.v).add T4_10.l.l.v).add T5_6.r.r.v) T1_1.r.r T2_8.r.l T3_7.r.l T4_10.l.l T5_6.r.r suffix7771 = some suffix7792 := by decide +kernel

private theorem ok_root_7_10_6_b29_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_8.r.l.v).add T3_7.r.l.v).add T4_10.l.r.v).add T5_6.r.l.v) T1_1.r.r T2_8.r.l T3_7.r.l T4_10.l.r T5_6.r.l suffix7792 = some suffix7793 := by decide +kernel

private theorem ok_root_7_10_6_b29_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_8.r.l.v).add T3_7.r.l.v).add T4_10.l.r.v).add T5_6.r.r.v) T1_1.r.r T2_8.r.l T3_7.r.l T4_10.l.r T5_6.r.r suffix7793 = some suffix7810 := by decide +kernel

private theorem ok_root_7_10_6_b29_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_8.r.l.v).add T3_7.r.r.v).add T4_10.l.l.v).add T5_6.r.l.v) T1_1.r.r T2_8.r.l T3_7.r.r T4_10.l.l T5_6.r.l suffix7810 = some suffix7811 := by decide +kernel

private theorem ok_root_7_10_6_b29_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_8.r.l.v).add T3_7.r.r.v).add T4_10.l.l.v).add T5_6.r.r.v) T1_1.r.r T2_8.r.l T3_7.r.r T4_10.l.l T5_6.r.r suffix7811 = some suffix7812 := by decide +kernel

private theorem ok_root_7_10_6_b29_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_8.r.l.v).add T3_7.r.r.v).add T4_10.l.r.v).add T5_6.r.l.v) T1_1.r.r T2_8.r.l T3_7.r.r T4_10.l.r T5_6.r.l suffix7812 = some suffix7813 := by decide +kernel

private theorem ok_root_7_10_6_b29_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_8.r.l.v).add T3_7.r.r.v).add T4_10.l.r.v).add T5_6.r.r.v) T1_1.r.r T2_8.r.l T3_7.r.r T4_10.l.r T5_6.r.r suffix7813 = some suffix7814 := by decide +kernel

private theorem ok_root_7_10_6_b29_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_8.r.r.v).add T3_7.r.l.v).add T4_10.l.l.v).add T5_6.r.l.v) T1_1.r.r T2_8.r.r T3_7.r.l T4_10.l.l T5_6.r.l suffix7814 = some suffix7814 := by decide +kernel

private theorem ok_root_7_10_6_b29_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_8.r.r.v).add T3_7.r.l.v).add T4_10.l.l.v).add T5_6.r.r.v) T1_1.r.r T2_8.r.r T3_7.r.l T4_10.l.l T5_6.r.r suffix7814 = some suffix7815 := by decide +kernel

private theorem ok_root_7_10_6_b29_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_8.r.r.v).add T3_7.r.l.v).add T4_10.l.r.v).add T5_6.r.l.v) T1_1.r.r T2_8.r.r T3_7.r.l T4_10.l.r T5_6.r.l suffix7815 = some suffix7815 := by decide +kernel

private theorem ok_root_7_10_6_b29_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_8.r.r.v).add T3_7.r.l.v).add T4_10.l.r.v).add T5_6.r.r.v) T1_1.r.r T2_8.r.r T3_7.r.l T4_10.l.r T5_6.r.r suffix7815 = some suffix7816 := by decide +kernel

private theorem ok_root_7_10_6_b29_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_8.r.r.v).add T3_7.r.r.v).add T4_10.l.l.v).add T5_6.r.l.v) T1_1.r.r T2_8.r.r T3_7.r.r T4_10.l.l T5_6.r.l suffix7816 = some suffix7816 := by decide +kernel

private theorem ok_root_7_10_6_b29_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_8.r.r.v).add T3_7.r.r.v).add T4_10.l.l.v).add T5_6.r.r.v) T1_1.r.r T2_8.r.r T3_7.r.r T4_10.l.l T5_6.r.r suffix7816 = some suffix7817 := by decide +kernel

private theorem ok_root_7_10_6_b29_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_8.r.r.v).add T3_7.r.r.v).add T4_10.l.r.v).add T5_6.r.l.v) T1_1.r.r T2_8.r.r T3_7.r.r T4_10.l.r T5_6.r.l suffix7817 = some suffix7817 := by decide +kernel

private theorem ok_root_7_10_6_b29_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_8.r.r.v).add T3_7.r.r.v).add T4_10.l.r.v).add T5_6.r.r.v) T1_1.r.r T2_8.r.r T3_7.r.r T4_10.l.r T5_6.r.r suffix7817 = some suffix7818 := by decide +kernel

private theorem ok_root_7_10_6_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_8.r.v).add T3_7.r.v).add T4_10.l.v).add T5_6.r.v) T1_1.r T2_8.r T3_7.r T4_10.l T5_6.r suffix7533 = some suffix7818 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_1.r T2_8.r T3_7.r T4_10.l T5_6.r suffix7534 = some suffix7818
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7770)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7706)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7639)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7587)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7554)
            · exact ok_root_7_10_6_b29_b0
            · exact ok_root_7_10_6_b29_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7606)
            · exact ok_root_7_10_6_b29_b2
            · exact ok_root_7_10_6_b29_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7672)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7640)
            · exact ok_root_7_10_6_b29_b4
            · exact ok_root_7_10_6_b29_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7673)
            · exact ok_root_7_10_6_b29_b6
            · exact ok_root_7_10_6_b29_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7766)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7734)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7707)
            · exact ok_root_7_10_6_b29_b8
            · exact ok_root_7_10_6_b29_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7735)
            · exact ok_root_7_10_6_b29_b10
            · exact ok_root_7_10_6_b29_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7768)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7767)
            · exact ok_root_7_10_6_b29_b12
            · exact ok_root_7_10_6_b29_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7769)
            · exact ok_root_7_10_6_b29_b14
            · exact ok_root_7_10_6_b29_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7814)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7810)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7792)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7771)
            · exact ok_root_7_10_6_b29_b16
            · exact ok_root_7_10_6_b29_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7793)
            · exact ok_root_7_10_6_b29_b18
            · exact ok_root_7_10_6_b29_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7812)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7811)
            · exact ok_root_7_10_6_b29_b20
            · exact ok_root_7_10_6_b29_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7813)
            · exact ok_root_7_10_6_b29_b22
            · exact ok_root_7_10_6_b29_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7816)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7815)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7814)
            · exact ok_root_7_10_6_b29_b24
            · exact ok_root_7_10_6_b29_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7815)
            · exact ok_root_7_10_6_b29_b26
            · exact ok_root_7_10_6_b29_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7817)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7816)
            · exact ok_root_7_10_6_b29_b28
            · exact ok_root_7_10_6_b29_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7817)
            · exact ok_root_7_10_6_b29_b30
            · exact ok_root_7_10_6_b29_b31

private theorem ok_root_7_10_6_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_8.r.v).add T3_7.r.v).add T4_10.r.v).add T5_6.l.v) T1_1.r T2_8.r T3_7.r T4_10.r T5_6.l suffix7818 = some suffix7819 := by decide +kernel

private theorem ok_root_7_10_6_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_8.r.v).add T3_7.r.v).add T4_10.r.v).add T5_6.r.v) T1_1.r T2_8.r T3_7.r T4_10.r T5_6.r suffix7819 = some suffix7922 := by decide +kernel

private theorem ok_root_7_10_6 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_1.v).add T2_8.v).add T3_7.v).add T4_10.v).add T5_6.v) T1_1 T2_8 T3_7 T4_10 T5_6 suffix3229 = some suffix7922 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_1 T2_8 T3_7 T4_10 T5_6 suffix3230 = some suffix7922
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6952)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5429)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4019)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3877)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3362)
            · exact ok_root_7_10_6_b0
            · exact ok_root_7_10_6_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3880)
            · exact ok_root_7_10_6_b2
            · exact ok_root_7_10_6_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5158)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4252)
            · exact ok_root_7_10_6_b4
            · exact ok_root_7_10_6_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5171)
            · exact ok_root_7_10_6_b6
            · exact ok_root_7_10_6_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5987)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5837)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5436)
            · exact ok_root_7_10_6_b8
            · exact ok_root_7_10_6_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5838)
            · exact ok_root_7_10_6_b10
            · exact ok_root_7_10_6_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6596)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5996)
            · exact ok_root_7_10_6_b12
            · exact ok_root_7_10_6_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6601)
            · exact ok_root_7_10_6_b14
            · exact ok_root_7_10_6_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7402)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7084)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7075)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6955)
            · exact ok_root_7_10_6_b16
            · exact ok_root_7_10_6_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7075)
            · exact ok_root_7_10_6_b18
            · exact ok_root_7_10_6_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7366)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7091)
            · exact ok_root_7_10_6_b20
            · exact ok_root_7_10_6_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7367)
            · exact ok_root_7_10_6_b22
            · exact ok_root_7_10_6_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7532)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7517)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7403)
            · exact ok_root_7_10_6_b24
            · exact ok_root_7_10_6_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7517)
            · exact ok_root_7_10_6_b26
            · exact ok_root_7_10_6_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7818)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7533)
            · exact ok_root_7_10_6_b28
            · exact ok_root_7_10_6_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7819)
            · exact ok_root_7_10_6_b30
            · exact ok_root_7_10_6_b31

private theorem ok_root_7_10_7_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_8.l.v).add T3_7.l.v).add T4_10.l.v).add T5_7.l.v) T1_1.l T2_8.l T3_7.l T4_10.l T5_7.l suffix7923 = some suffix8080 := by decide +kernel

private theorem ok_root_7_10_7_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_8.l.v).add T3_7.l.v).add T4_10.l.v).add T5_7.r.v) T1_1.l T2_8.l T3_7.l T4_10.l T5_7.r suffix8080 = some suffix8081 := by decide +kernel

private theorem ok_root_7_10_7_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_8.l.v).add T3_7.l.v).add T4_10.r.v).add T5_7.l.v) T1_1.l T2_8.l T3_7.l T4_10.r T5_7.l suffix8081 = some suffix8162 := by decide +kernel

private theorem ok_root_7_10_7_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_8.l.v).add T3_7.l.v).add T4_10.r.v).add T5_7.r.v) T1_1.l T2_8.l T3_7.l T4_10.r T5_7.r suffix8162 = some suffix8163 := by decide +kernel

private theorem ok_root_7_10_7_b4_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.l.l.v).add T3_7.r.l.v).add T4_10.l.l.v).add T5_7.l.l.v) T1_1.l.l T2_8.l.l T3_7.r.l T4_10.l.l T5_7.l.l suffix8164 = some suffix8165 := by decide +kernel

private theorem ok_root_7_10_7_b4_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.l.l.v).add T3_7.r.l.v).add T4_10.l.l.v).add T5_7.l.r.v) T1_1.l.l T2_8.l.l T3_7.r.l T4_10.l.l T5_7.l.r suffix8165 = some suffix8166 := by decide +kernel

private theorem ok_root_7_10_7_b4_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.l.l.v).add T3_7.r.l.v).add T4_10.l.r.v).add T5_7.l.l.v) T1_1.l.l T2_8.l.l T3_7.r.l T4_10.l.r T5_7.l.l suffix8166 = some suffix8167 := by decide +kernel

private theorem ok_root_7_10_7_b4_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.l.l.v).add T3_7.r.l.v).add T4_10.l.r.v).add T5_7.l.r.v) T1_1.l.l T2_8.l.l T3_7.r.l T4_10.l.r T5_7.l.r suffix8167 = some suffix8168 := by decide +kernel

private theorem ok_root_7_10_7_b4_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.l.l.v).add T3_7.r.r.v).add T4_10.l.l.v).add T5_7.l.l.v) T1_1.l.l T2_8.l.l T3_7.r.r T4_10.l.l T5_7.l.l suffix8168 = some suffix8169 := by decide +kernel

private theorem ok_root_7_10_7_b4_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.l.l.v).add T3_7.r.r.v).add T4_10.l.l.v).add T5_7.l.r.v) T1_1.l.l T2_8.l.l T3_7.r.r T4_10.l.l T5_7.l.r suffix8169 = some suffix8169 := by decide +kernel

private theorem ok_root_7_10_7_b4_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.l.l.v).add T3_7.r.r.v).add T4_10.l.r.v).add T5_7.l.l.v) T1_1.l.l T2_8.l.l T3_7.r.r T4_10.l.r T5_7.l.l suffix8169 = some suffix8170 := by decide +kernel

private theorem ok_root_7_10_7_b4_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.l.l.v).add T3_7.r.r.v).add T4_10.l.r.v).add T5_7.l.r.v) T1_1.l.l T2_8.l.l T3_7.r.r T4_10.l.r T5_7.l.r suffix8170 = some suffix8170 := by decide +kernel

private theorem ok_root_7_10_7_b4_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.l.r.v).add T3_7.r.l.v).add T4_10.l.l.v).add T5_7.l.l.v) T1_1.l.l T2_8.l.r T3_7.r.l T4_10.l.l T5_7.l.l suffix8170 = some suffix8203 := by decide +kernel

private theorem ok_root_7_10_7_b4_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.l.r.v).add T3_7.r.l.v).add T4_10.l.l.v).add T5_7.l.r.v) T1_1.l.l T2_8.l.r T3_7.r.l T4_10.l.l T5_7.l.r suffix8203 = some suffix8204 := by decide +kernel

private theorem ok_root_7_10_7_b4_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.l.r.v).add T3_7.r.l.v).add T4_10.l.r.v).add T5_7.l.l.v) T1_1.l.l T2_8.l.r T3_7.r.l T4_10.l.r T5_7.l.l suffix8204 = some suffix8237 := by decide +kernel

private theorem ok_root_7_10_7_b4_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.l.r.v).add T3_7.r.l.v).add T4_10.l.r.v).add T5_7.l.r.v) T1_1.l.l T2_8.l.r T3_7.r.l T4_10.l.r T5_7.l.r suffix8237 = some suffix8238 := by decide +kernel

private theorem ok_root_7_10_7_b4_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.l.r.v).add T3_7.r.r.v).add T4_10.l.l.v).add T5_7.l.l.v) T1_1.l.l T2_8.l.r T3_7.r.r T4_10.l.l T5_7.l.l suffix8238 = some suffix8263 := by decide +kernel

private theorem ok_root_7_10_7_b4_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.l.r.v).add T3_7.r.r.v).add T4_10.l.l.v).add T5_7.l.r.v) T1_1.l.l T2_8.l.r T3_7.r.r T4_10.l.l T5_7.l.r suffix8263 = some suffix8264 := by decide +kernel

private theorem ok_root_7_10_7_b4_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.l.r.v).add T3_7.r.r.v).add T4_10.l.r.v).add T5_7.l.l.v) T1_1.l.l T2_8.l.r T3_7.r.r T4_10.l.r T5_7.l.l suffix8264 = some suffix8295 := by decide +kernel

private theorem ok_root_7_10_7_b4_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.l.r.v).add T3_7.r.r.v).add T4_10.l.r.v).add T5_7.l.r.v) T1_1.l.l T2_8.l.r T3_7.r.r T4_10.l.r T5_7.l.r suffix8295 = some suffix8296 := by decide +kernel

private theorem ok_root_7_10_7_b4_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_8.l.l.v).add T3_7.r.l.v).add T4_10.l.l.v).add T5_7.l.l.v) T1_1.l.r T2_8.l.l T3_7.r.l T4_10.l.l T5_7.l.l suffix8296 = some suffix8297 := by decide +kernel

private theorem ok_root_7_10_7_b4_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_8.l.l.v).add T3_7.r.l.v).add T4_10.l.l.v).add T5_7.l.r.v) T1_1.l.r T2_8.l.l T3_7.r.l T4_10.l.l T5_7.l.r suffix8297 = some suffix8298 := by decide +kernel

private theorem ok_root_7_10_7_b4_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_8.l.l.v).add T3_7.r.l.v).add T4_10.l.r.v).add T5_7.l.l.v) T1_1.l.r T2_8.l.l T3_7.r.l T4_10.l.r T5_7.l.l suffix8298 = some suffix8299 := by decide +kernel

private theorem ok_root_7_10_7_b4_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_8.l.l.v).add T3_7.r.l.v).add T4_10.l.r.v).add T5_7.l.r.v) T1_1.l.r T2_8.l.l T3_7.r.l T4_10.l.r T5_7.l.r suffix8299 = some suffix8300 := by decide +kernel

private theorem ok_root_7_10_7_b4_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_8.l.l.v).add T3_7.r.r.v).add T4_10.l.l.v).add T5_7.l.l.v) T1_1.l.r T2_8.l.l T3_7.r.r T4_10.l.l T5_7.l.l suffix8300 = some suffix8301 := by decide +kernel

private theorem ok_root_7_10_7_b4_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_8.l.l.v).add T3_7.r.r.v).add T4_10.l.l.v).add T5_7.l.r.v) T1_1.l.r T2_8.l.l T3_7.r.r T4_10.l.l T5_7.l.r suffix8301 = some suffix8301 := by decide +kernel

private theorem ok_root_7_10_7_b4_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_8.l.l.v).add T3_7.r.r.v).add T4_10.l.r.v).add T5_7.l.l.v) T1_1.l.r T2_8.l.l T3_7.r.r T4_10.l.r T5_7.l.l suffix8301 = some suffix8302 := by decide +kernel

private theorem ok_root_7_10_7_b4_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_8.l.l.v).add T3_7.r.r.v).add T4_10.l.r.v).add T5_7.l.r.v) T1_1.l.r T2_8.l.l T3_7.r.r T4_10.l.r T5_7.l.r suffix8302 = some suffix8302 := by decide +kernel

private theorem ok_root_7_10_7_b4_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_8.l.r.v).add T3_7.r.l.v).add T4_10.l.l.v).add T5_7.l.l.v) T1_1.l.r T2_8.l.r T3_7.r.l T4_10.l.l T5_7.l.l suffix8302 = some suffix8335 := by decide +kernel

private theorem ok_root_7_10_7_b4_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_8.l.r.v).add T3_7.r.l.v).add T4_10.l.l.v).add T5_7.l.r.v) T1_1.l.r T2_8.l.r T3_7.r.l T4_10.l.l T5_7.l.r suffix8335 = some suffix8336 := by decide +kernel

private theorem ok_root_7_10_7_b4_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_8.l.r.v).add T3_7.r.l.v).add T4_10.l.r.v).add T5_7.l.l.v) T1_1.l.r T2_8.l.r T3_7.r.l T4_10.l.r T5_7.l.l suffix8336 = some suffix8369 := by decide +kernel

private theorem ok_root_7_10_7_b4_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_8.l.r.v).add T3_7.r.l.v).add T4_10.l.r.v).add T5_7.l.r.v) T1_1.l.r T2_8.l.r T3_7.r.l T4_10.l.r T5_7.l.r suffix8369 = some suffix8370 := by decide +kernel

private theorem ok_root_7_10_7_b4_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_8.l.r.v).add T3_7.r.r.v).add T4_10.l.l.v).add T5_7.l.l.v) T1_1.l.r T2_8.l.r T3_7.r.r T4_10.l.l T5_7.l.l suffix8370 = some suffix8403 := by decide +kernel

private theorem ok_root_7_10_7_b4_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_8.l.r.v).add T3_7.r.r.v).add T4_10.l.l.v).add T5_7.l.r.v) T1_1.l.r T2_8.l.r T3_7.r.r T4_10.l.l T5_7.l.r suffix8403 = some suffix8404 := by decide +kernel

private theorem ok_root_7_10_7_b4_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_8.l.r.v).add T3_7.r.r.v).add T4_10.l.r.v).add T5_7.l.l.v) T1_1.l.r T2_8.l.r T3_7.r.r T4_10.l.r T5_7.l.l suffix8404 = some suffix8437 := by decide +kernel

private theorem ok_root_7_10_7_b4_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_8.l.r.v).add T3_7.r.r.v).add T4_10.l.r.v).add T5_7.l.r.v) T1_1.l.r T2_8.l.r T3_7.r.r T4_10.l.r T5_7.l.r suffix8437 = some suffix8438 := by decide +kernel

private theorem ok_root_7_10_7_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_8.l.v).add T3_7.r.v).add T4_10.l.v).add T5_7.l.v) T1_1.l T2_8.l T3_7.r T4_10.l T5_7.l suffix8163 = some suffix8438 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_1.l T2_8.l T3_7.r T4_10.l T5_7.l suffix8164 = some suffix8438
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8296)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8170)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8168)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8166)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8165)
            · exact ok_root_7_10_7_b4_b0
            · exact ok_root_7_10_7_b4_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8167)
            · exact ok_root_7_10_7_b4_b2
            · exact ok_root_7_10_7_b4_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8169)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8169)
            · exact ok_root_7_10_7_b4_b4
            · exact ok_root_7_10_7_b4_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8170)
            · exact ok_root_7_10_7_b4_b6
            · exact ok_root_7_10_7_b4_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8238)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8204)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8203)
            · exact ok_root_7_10_7_b4_b8
            · exact ok_root_7_10_7_b4_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8237)
            · exact ok_root_7_10_7_b4_b10
            · exact ok_root_7_10_7_b4_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8264)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8263)
            · exact ok_root_7_10_7_b4_b12
            · exact ok_root_7_10_7_b4_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8295)
            · exact ok_root_7_10_7_b4_b14
            · exact ok_root_7_10_7_b4_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8302)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8300)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8298)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8297)
            · exact ok_root_7_10_7_b4_b16
            · exact ok_root_7_10_7_b4_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8299)
            · exact ok_root_7_10_7_b4_b18
            · exact ok_root_7_10_7_b4_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8301)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8301)
            · exact ok_root_7_10_7_b4_b20
            · exact ok_root_7_10_7_b4_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8302)
            · exact ok_root_7_10_7_b4_b22
            · exact ok_root_7_10_7_b4_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8370)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8336)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8335)
            · exact ok_root_7_10_7_b4_b24
            · exact ok_root_7_10_7_b4_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8369)
            · exact ok_root_7_10_7_b4_b26
            · exact ok_root_7_10_7_b4_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8404)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8403)
            · exact ok_root_7_10_7_b4_b28
            · exact ok_root_7_10_7_b4_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8437)
            · exact ok_root_7_10_7_b4_b30
            · exact ok_root_7_10_7_b4_b31

private theorem ok_root_7_10_7_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_8.l.v).add T3_7.r.v).add T4_10.l.v).add T5_7.r.v) T1_1.l T2_8.l T3_7.r T4_10.l T5_7.r suffix8438 = some suffix8439 := by decide +kernel

private theorem ok_root_7_10_7_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_8.l.v).add T3_7.r.v).add T4_10.r.v).add T5_7.l.v) T1_1.l T2_8.l T3_7.r T4_10.r T5_7.l suffix8439 = some suffix8591 := by decide +kernel

private theorem ok_root_7_10_7_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_8.l.v).add T3_7.r.v).add T4_10.r.v).add T5_7.r.v) T1_1.l T2_8.l T3_7.r T4_10.r T5_7.r suffix8591 = some suffix8592 := by decide +kernel

private theorem ok_root_7_10_7_b8_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.r.l.v).add T3_7.l.l.v).add T4_10.l.l.v).add T5_7.l.l.v) T1_1.l.l T2_8.r.l T3_7.l.l T4_10.l.l T5_7.l.l suffix8593 = some suffix8594 := by decide +kernel

private theorem ok_root_7_10_7_b8_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.r.l.v).add T3_7.l.l.v).add T4_10.l.l.v).add T5_7.l.r.v) T1_1.l.l T2_8.r.l T3_7.l.l T4_10.l.l T5_7.l.r suffix8594 = some suffix8595 := by decide +kernel

private theorem ok_root_7_10_7_b8_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.r.l.v).add T3_7.l.l.v).add T4_10.l.r.v).add T5_7.l.l.v) T1_1.l.l T2_8.r.l T3_7.l.l T4_10.l.r T5_7.l.l suffix8595 = some suffix8596 := by decide +kernel

private theorem ok_root_7_10_7_b8_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.r.l.v).add T3_7.l.l.v).add T4_10.l.r.v).add T5_7.l.r.v) T1_1.l.l T2_8.r.l T3_7.l.l T4_10.l.r T5_7.l.r suffix8596 = some suffix8597 := by decide +kernel

private theorem ok_root_7_10_7_b8_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.r.l.v).add T3_7.l.r.v).add T4_10.l.l.v).add T5_7.l.l.v) T1_1.l.l T2_8.r.l T3_7.l.r T4_10.l.l T5_7.l.l suffix8597 = some suffix8630 := by decide +kernel

private theorem ok_root_7_10_7_b8_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.r.l.v).add T3_7.l.r.v).add T4_10.l.l.v).add T5_7.l.r.v) T1_1.l.l T2_8.r.l T3_7.l.r T4_10.l.l T5_7.l.r suffix8630 = some suffix8658 := by decide +kernel

private theorem ok_root_7_10_7_b8_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.r.l.v).add T3_7.l.r.v).add T4_10.l.r.v).add T5_7.l.l.v) T1_1.l.l T2_8.r.l T3_7.l.r T4_10.l.r T5_7.l.l suffix8658 = some suffix8691 := by decide +kernel

private theorem ok_root_7_10_7_b8_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.r.l.v).add T3_7.l.r.v).add T4_10.l.r.v).add T5_7.l.r.v) T1_1.l.l T2_8.r.l T3_7.l.r T4_10.l.r T5_7.l.r suffix8691 = some suffix8724 := by decide +kernel

private theorem ok_root_7_10_7_b8_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.r.r.v).add T3_7.l.l.v).add T4_10.l.l.v).add T5_7.l.l.v) T1_1.l.l T2_8.r.r T3_7.l.l T4_10.l.l T5_7.l.l suffix8724 = some suffix8725 := by decide +kernel

private theorem ok_root_7_10_7_b8_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.r.r.v).add T3_7.l.l.v).add T4_10.l.l.v).add T5_7.l.r.v) T1_1.l.l T2_8.r.r T3_7.l.l T4_10.l.l T5_7.l.r suffix8725 = some suffix8726 := by decide +kernel

private theorem ok_root_7_10_7_b8_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.r.r.v).add T3_7.l.l.v).add T4_10.l.r.v).add T5_7.l.l.v) T1_1.l.l T2_8.r.r T3_7.l.l T4_10.l.r T5_7.l.l suffix8726 = some suffix8727 := by decide +kernel

private theorem ok_root_7_10_7_b8_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.r.r.v).add T3_7.l.l.v).add T4_10.l.r.v).add T5_7.l.r.v) T1_1.l.l T2_8.r.r T3_7.l.l T4_10.l.r T5_7.l.r suffix8727 = some suffix8728 := by decide +kernel

private theorem ok_root_7_10_7_b8_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.r.r.v).add T3_7.l.r.v).add T4_10.l.l.v).add T5_7.l.l.v) T1_1.l.l T2_8.r.r T3_7.l.r T4_10.l.l T5_7.l.l suffix8728 = some suffix8758 := by decide +kernel

private theorem ok_root_7_10_7_b8_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.r.r.v).add T3_7.l.r.v).add T4_10.l.l.v).add T5_7.l.r.v) T1_1.l.l T2_8.r.r T3_7.l.r T4_10.l.l T5_7.l.r suffix8758 = some suffix8774 := by decide +kernel

private theorem ok_root_7_10_7_b8_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.r.r.v).add T3_7.l.r.v).add T4_10.l.r.v).add T5_7.l.l.v) T1_1.l.l T2_8.r.r T3_7.l.r T4_10.l.r T5_7.l.l suffix8774 = some suffix8807 := by decide +kernel

private theorem ok_root_7_10_7_b8_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.r.r.v).add T3_7.l.r.v).add T4_10.l.r.v).add T5_7.l.r.v) T1_1.l.l T2_8.r.r T3_7.l.r T4_10.l.r T5_7.l.r suffix8807 = some suffix8839 := by decide +kernel

private theorem ok_root_7_10_7_b8_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_8.r.l.v).add T3_7.l.l.v).add T4_10.l.l.v).add T5_7.l.l.v) T1_1.l.r T2_8.r.l T3_7.l.l T4_10.l.l T5_7.l.l suffix8839 = some suffix8840 := by decide +kernel

private theorem ok_root_7_10_7_b8_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_8.r.l.v).add T3_7.l.l.v).add T4_10.l.l.v).add T5_7.l.r.v) T1_1.l.r T2_8.r.l T3_7.l.l T4_10.l.l T5_7.l.r suffix8840 = some suffix8841 := by decide +kernel

private theorem ok_root_7_10_7_b8_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_8.r.l.v).add T3_7.l.l.v).add T4_10.l.r.v).add T5_7.l.l.v) T1_1.l.r T2_8.r.l T3_7.l.l T4_10.l.r T5_7.l.l suffix8841 = some suffix8842 := by decide +kernel

private theorem ok_root_7_10_7_b8_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_8.r.l.v).add T3_7.l.l.v).add T4_10.l.r.v).add T5_7.l.r.v) T1_1.l.r T2_8.r.l T3_7.l.l T4_10.l.r T5_7.l.r suffix8842 = some suffix8843 := by decide +kernel

private theorem ok_root_7_10_7_b8_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_8.r.l.v).add T3_7.l.r.v).add T4_10.l.l.v).add T5_7.l.l.v) T1_1.l.r T2_8.r.l T3_7.l.r T4_10.l.l T5_7.l.l suffix8843 = some suffix8876 := by decide +kernel

private theorem ok_root_7_10_7_b8_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_8.r.l.v).add T3_7.l.r.v).add T4_10.l.l.v).add T5_7.l.r.v) T1_1.l.r T2_8.r.l T3_7.l.r T4_10.l.l T5_7.l.r suffix8876 = some suffix8909 := by decide +kernel

private theorem ok_root_7_10_7_b8_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_8.r.l.v).add T3_7.l.r.v).add T4_10.l.r.v).add T5_7.l.l.v) T1_1.l.r T2_8.r.l T3_7.l.r T4_10.l.r T5_7.l.l suffix8909 = some suffix8942 := by decide +kernel

private theorem ok_root_7_10_7_b8_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_8.r.l.v).add T3_7.l.r.v).add T4_10.l.r.v).add T5_7.l.r.v) T1_1.l.r T2_8.r.l T3_7.l.r T4_10.l.r T5_7.l.r suffix8942 = some suffix8975 := by decide +kernel

private theorem ok_root_7_10_7_b8_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_8.r.r.v).add T3_7.l.l.v).add T4_10.l.l.v).add T5_7.l.l.v) T1_1.l.r T2_8.r.r T3_7.l.l T4_10.l.l T5_7.l.l suffix8975 = some suffix8976 := by decide +kernel

private theorem ok_root_7_10_7_b8_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_8.r.r.v).add T3_7.l.l.v).add T4_10.l.l.v).add T5_7.l.r.v) T1_1.l.r T2_8.r.r T3_7.l.l T4_10.l.l T5_7.l.r suffix8976 = some suffix8977 := by decide +kernel

private theorem ok_root_7_10_7_b8_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_8.r.r.v).add T3_7.l.l.v).add T4_10.l.r.v).add T5_7.l.l.v) T1_1.l.r T2_8.r.r T3_7.l.l T4_10.l.r T5_7.l.l suffix8977 = some suffix8978 := by decide +kernel

private theorem ok_root_7_10_7_b8_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_8.r.r.v).add T3_7.l.l.v).add T4_10.l.r.v).add T5_7.l.r.v) T1_1.l.r T2_8.r.r T3_7.l.l T4_10.l.r T5_7.l.r suffix8978 = some suffix8979 := by decide +kernel

private theorem ok_root_7_10_7_b8_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_8.r.r.v).add T3_7.l.r.v).add T4_10.l.l.v).add T5_7.l.l.v) T1_1.l.r T2_8.r.r T3_7.l.r T4_10.l.l T5_7.l.l suffix8979 = some suffix9012 := by decide +kernel

private theorem ok_root_7_10_7_b8_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_8.r.r.v).add T3_7.l.r.v).add T4_10.l.l.v).add T5_7.l.r.v) T1_1.l.r T2_8.r.r T3_7.l.r T4_10.l.l T5_7.l.r suffix9012 = some suffix9041 := by decide +kernel

private theorem ok_root_7_10_7_b8_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_8.r.r.v).add T3_7.l.r.v).add T4_10.l.r.v).add T5_7.l.l.v) T1_1.l.r T2_8.r.r T3_7.l.r T4_10.l.r T5_7.l.l suffix9041 = some suffix9074 := by decide +kernel

private theorem ok_root_7_10_7_b8_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_8.r.r.v).add T3_7.l.r.v).add T4_10.l.r.v).add T5_7.l.r.v) T1_1.l.r T2_8.r.r T3_7.l.r T4_10.l.r T5_7.l.r suffix9074 = some suffix9107 := by decide +kernel

private theorem ok_root_7_10_7_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_8.r.v).add T3_7.l.v).add T4_10.l.v).add T5_7.l.v) T1_1.l T2_8.r T3_7.l T4_10.l T5_7.l suffix8592 = some suffix9107 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_1.l T2_8.r T3_7.l T4_10.l T5_7.l suffix8593 = some suffix9107
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8839)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8724)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8597)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8595)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8594)
            · exact ok_root_7_10_7_b8_b0
            · exact ok_root_7_10_7_b8_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8596)
            · exact ok_root_7_10_7_b8_b2
            · exact ok_root_7_10_7_b8_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8658)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8630)
            · exact ok_root_7_10_7_b8_b4
            · exact ok_root_7_10_7_b8_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8691)
            · exact ok_root_7_10_7_b8_b6
            · exact ok_root_7_10_7_b8_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8728)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8726)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8725)
            · exact ok_root_7_10_7_b8_b8
            · exact ok_root_7_10_7_b8_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8727)
            · exact ok_root_7_10_7_b8_b10
            · exact ok_root_7_10_7_b8_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8774)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8758)
            · exact ok_root_7_10_7_b8_b12
            · exact ok_root_7_10_7_b8_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8807)
            · exact ok_root_7_10_7_b8_b14
            · exact ok_root_7_10_7_b8_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8975)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8843)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8841)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8840)
            · exact ok_root_7_10_7_b8_b16
            · exact ok_root_7_10_7_b8_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8842)
            · exact ok_root_7_10_7_b8_b18
            · exact ok_root_7_10_7_b8_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8909)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8876)
            · exact ok_root_7_10_7_b8_b20
            · exact ok_root_7_10_7_b8_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8942)
            · exact ok_root_7_10_7_b8_b22
            · exact ok_root_7_10_7_b8_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8979)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8977)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8976)
            · exact ok_root_7_10_7_b8_b24
            · exact ok_root_7_10_7_b8_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8978)
            · exact ok_root_7_10_7_b8_b26
            · exact ok_root_7_10_7_b8_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9041)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9012)
            · exact ok_root_7_10_7_b8_b28
            · exact ok_root_7_10_7_b8_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9074)
            · exact ok_root_7_10_7_b8_b30
            · exact ok_root_7_10_7_b8_b31

private theorem ok_root_7_10_7_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_8.r.v).add T3_7.l.v).add T4_10.l.v).add T5_7.r.v) T1_1.l T2_8.r T3_7.l T4_10.l T5_7.r suffix9107 = some suffix9117 := by decide +kernel

private theorem ok_root_7_10_7_b10_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.r.l.v).add T3_7.l.l.v).add T4_10.r.l.v).add T5_7.l.l.v) T1_1.l.l T2_8.r.l T3_7.l.l T4_10.r.l T5_7.l.l suffix9118 = some suffix9119 := by decide +kernel

private theorem ok_root_7_10_7_b10_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.r.l.v).add T3_7.l.l.v).add T4_10.r.l.v).add T5_7.l.r.v) T1_1.l.l T2_8.r.l T3_7.l.l T4_10.r.l T5_7.l.r suffix9119 = some suffix9120 := by decide +kernel

private theorem ok_root_7_10_7_b10_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.r.l.v).add T3_7.l.l.v).add T4_10.r.r.v).add T5_7.l.l.v) T1_1.l.l T2_8.r.l T3_7.l.l T4_10.r.r T5_7.l.l suffix9120 = some suffix9121 := by decide +kernel

private theorem ok_root_7_10_7_b10_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.r.l.v).add T3_7.l.l.v).add T4_10.r.r.v).add T5_7.l.r.v) T1_1.l.l T2_8.r.l T3_7.l.l T4_10.r.r T5_7.l.r suffix9121 = some suffix9122 := by decide +kernel

private theorem ok_root_7_10_7_b10_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.r.l.v).add T3_7.l.r.v).add T4_10.r.l.v).add T5_7.l.l.v) T1_1.l.l T2_8.r.l T3_7.l.r T4_10.r.l T5_7.l.l suffix9122 = some suffix9155 := by decide +kernel

private theorem ok_root_7_10_7_b10_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.r.l.v).add T3_7.l.r.v).add T4_10.r.l.v).add T5_7.l.r.v) T1_1.l.l T2_8.r.l T3_7.l.r T4_10.r.l T5_7.l.r suffix9155 = some suffix9186 := by decide +kernel

private theorem ok_root_7_10_7_b10_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.r.l.v).add T3_7.l.r.v).add T4_10.r.r.v).add T5_7.l.l.v) T1_1.l.l T2_8.r.l T3_7.l.r T4_10.r.r T5_7.l.l suffix9186 = some suffix9211 := by decide +kernel

private theorem ok_root_7_10_7_b10_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.r.l.v).add T3_7.l.r.v).add T4_10.r.r.v).add T5_7.l.r.v) T1_1.l.l T2_8.r.l T3_7.l.r T4_10.r.r T5_7.l.r suffix9211 = some suffix9223 := by decide +kernel

private theorem ok_root_7_10_7_b10_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.r.r.v).add T3_7.l.l.v).add T4_10.r.l.v).add T5_7.l.l.v) T1_1.l.l T2_8.r.r T3_7.l.l T4_10.r.l T5_7.l.l suffix9223 = some suffix9224 := by decide +kernel

private theorem ok_root_7_10_7_b10_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.r.r.v).add T3_7.l.l.v).add T4_10.r.l.v).add T5_7.l.r.v) T1_1.l.l T2_8.r.r T3_7.l.l T4_10.r.l T5_7.l.r suffix9224 = some suffix9225 := by decide +kernel

private theorem ok_root_7_10_7_b10_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.r.r.v).add T3_7.l.l.v).add T4_10.r.r.v).add T5_7.l.l.v) T1_1.l.l T2_8.r.r T3_7.l.l T4_10.r.r T5_7.l.l suffix9225 = some suffix9226 := by decide +kernel

private theorem ok_root_7_10_7_b10_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.r.r.v).add T3_7.l.l.v).add T4_10.r.r.v).add T5_7.l.r.v) T1_1.l.l T2_8.r.r T3_7.l.l T4_10.r.r T5_7.l.r suffix9226 = some suffix9227 := by decide +kernel

private theorem ok_root_7_10_7_b10_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.r.r.v).add T3_7.l.r.v).add T4_10.r.l.v).add T5_7.l.l.v) T1_1.l.l T2_8.r.r T3_7.l.r T4_10.r.l T5_7.l.l suffix9227 = some suffix9260 := by decide +kernel

private theorem ok_root_7_10_7_b10_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.r.r.v).add T3_7.l.r.v).add T4_10.r.l.v).add T5_7.l.r.v) T1_1.l.l T2_8.r.r T3_7.l.r T4_10.r.l T5_7.l.r suffix9260 = some suffix9292 := by decide +kernel

private theorem ok_root_7_10_7_b10_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.r.r.v).add T3_7.l.r.v).add T4_10.r.r.v).add T5_7.l.l.v) T1_1.l.l T2_8.r.r T3_7.l.r T4_10.r.r T5_7.l.l suffix9292 = some suffix9316 := by decide +kernel

private theorem ok_root_7_10_7_b10_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.r.r.v).add T3_7.l.r.v).add T4_10.r.r.v).add T5_7.l.r.v) T1_1.l.l T2_8.r.r T3_7.l.r T4_10.r.r T5_7.l.r suffix9316 = some suffix9336 := by decide +kernel

private theorem ok_root_7_10_7_b10_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_8.r.l.v).add T3_7.l.l.v).add T4_10.r.l.v).add T5_7.l.l.v) T1_1.l.r T2_8.r.l T3_7.l.l T4_10.r.l T5_7.l.l suffix9336 = some suffix9337 := by decide +kernel

private theorem ok_root_7_10_7_b10_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_8.r.l.v).add T3_7.l.l.v).add T4_10.r.l.v).add T5_7.l.r.v) T1_1.l.r T2_8.r.l T3_7.l.l T4_10.r.l T5_7.l.r suffix9337 = some suffix9338 := by decide +kernel

private theorem ok_root_7_10_7_b10_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_8.r.l.v).add T3_7.l.l.v).add T4_10.r.r.v).add T5_7.l.l.v) T1_1.l.r T2_8.r.l T3_7.l.l T4_10.r.r T5_7.l.l suffix9338 = some suffix9339 := by decide +kernel

private theorem ok_root_7_10_7_b10_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_8.r.l.v).add T3_7.l.l.v).add T4_10.r.r.v).add T5_7.l.r.v) T1_1.l.r T2_8.r.l T3_7.l.l T4_10.r.r T5_7.l.r suffix9339 = some suffix9339 := by decide +kernel

private theorem ok_root_7_10_7_b10_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_8.r.l.v).add T3_7.l.r.v).add T4_10.r.l.v).add T5_7.l.l.v) T1_1.l.r T2_8.r.l T3_7.l.r T4_10.r.l T5_7.l.l suffix9339 = some suffix9372 := by decide +kernel

private theorem ok_root_7_10_7_b10_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_8.r.l.v).add T3_7.l.r.v).add T4_10.r.l.v).add T5_7.l.r.v) T1_1.l.r T2_8.r.l T3_7.l.r T4_10.r.l T5_7.l.r suffix9372 = some suffix9402 := by decide +kernel

private theorem ok_root_7_10_7_b10_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_8.r.l.v).add T3_7.l.r.v).add T4_10.r.r.v).add T5_7.l.l.v) T1_1.l.r T2_8.r.l T3_7.l.r T4_10.r.r T5_7.l.l suffix9402 = some suffix9420 := by decide +kernel

private theorem ok_root_7_10_7_b10_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_8.r.l.v).add T3_7.l.r.v).add T4_10.r.r.v).add T5_7.l.r.v) T1_1.l.r T2_8.r.l T3_7.l.r T4_10.r.r T5_7.l.r suffix9420 = some suffix9430 := by decide +kernel

private theorem ok_root_7_10_7_b10_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_8.r.r.v).add T3_7.l.l.v).add T4_10.r.l.v).add T5_7.l.l.v) T1_1.l.r T2_8.r.r T3_7.l.l T4_10.r.l T5_7.l.l suffix9430 = some suffix9431 := by decide +kernel

private theorem ok_root_7_10_7_b10_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_8.r.r.v).add T3_7.l.l.v).add T4_10.r.l.v).add T5_7.l.r.v) T1_1.l.r T2_8.r.r T3_7.l.l T4_10.r.l T5_7.l.r suffix9431 = some suffix9432 := by decide +kernel

private theorem ok_root_7_10_7_b10_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_8.r.r.v).add T3_7.l.l.v).add T4_10.r.r.v).add T5_7.l.l.v) T1_1.l.r T2_8.r.r T3_7.l.l T4_10.r.r T5_7.l.l suffix9432 = some suffix9433 := by decide +kernel

private theorem ok_root_7_10_7_b10_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_8.r.r.v).add T3_7.l.l.v).add T4_10.r.r.v).add T5_7.l.r.v) T1_1.l.r T2_8.r.r T3_7.l.l T4_10.r.r T5_7.l.r suffix9433 = some suffix9434 := by decide +kernel

private theorem ok_root_7_10_7_b10_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_8.r.r.v).add T3_7.l.r.v).add T4_10.r.l.v).add T5_7.l.l.v) T1_1.l.r T2_8.r.r T3_7.l.r T4_10.r.l T5_7.l.l suffix9434 = some suffix9467 := by decide +kernel

private theorem ok_root_7_10_7_b10_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_8.r.r.v).add T3_7.l.r.v).add T4_10.r.l.v).add T5_7.l.r.v) T1_1.l.r T2_8.r.r T3_7.l.r T4_10.r.l T5_7.l.r suffix9467 = some suffix9500 := by decide +kernel

private theorem ok_root_7_10_7_b10_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_8.r.r.v).add T3_7.l.r.v).add T4_10.r.r.v).add T5_7.l.l.v) T1_1.l.r T2_8.r.r T3_7.l.r T4_10.r.r T5_7.l.l suffix9500 = some suffix9522 := by decide +kernel

private theorem ok_root_7_10_7_b10_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_8.r.r.v).add T3_7.l.r.v).add T4_10.r.r.v).add T5_7.l.r.v) T1_1.l.r T2_8.r.r T3_7.l.r T4_10.r.r T5_7.l.r suffix9522 = some suffix9545 := by decide +kernel

private theorem ok_root_7_10_7_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_8.r.v).add T3_7.l.v).add T4_10.r.v).add T5_7.l.v) T1_1.l T2_8.r T3_7.l T4_10.r T5_7.l suffix9117 = some suffix9545 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_1.l T2_8.r T3_7.l T4_10.r T5_7.l suffix9118 = some suffix9545
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9336)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9223)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9122)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9120)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9119)
            · exact ok_root_7_10_7_b10_b0
            · exact ok_root_7_10_7_b10_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9121)
            · exact ok_root_7_10_7_b10_b2
            · exact ok_root_7_10_7_b10_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9186)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9155)
            · exact ok_root_7_10_7_b10_b4
            · exact ok_root_7_10_7_b10_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9211)
            · exact ok_root_7_10_7_b10_b6
            · exact ok_root_7_10_7_b10_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9227)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9225)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9224)
            · exact ok_root_7_10_7_b10_b8
            · exact ok_root_7_10_7_b10_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9226)
            · exact ok_root_7_10_7_b10_b10
            · exact ok_root_7_10_7_b10_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9292)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9260)
            · exact ok_root_7_10_7_b10_b12
            · exact ok_root_7_10_7_b10_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9316)
            · exact ok_root_7_10_7_b10_b14
            · exact ok_root_7_10_7_b10_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9430)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9339)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9338)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9337)
            · exact ok_root_7_10_7_b10_b16
            · exact ok_root_7_10_7_b10_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9339)
            · exact ok_root_7_10_7_b10_b18
            · exact ok_root_7_10_7_b10_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9402)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9372)
            · exact ok_root_7_10_7_b10_b20
            · exact ok_root_7_10_7_b10_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9420)
            · exact ok_root_7_10_7_b10_b22
            · exact ok_root_7_10_7_b10_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9434)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9432)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9431)
            · exact ok_root_7_10_7_b10_b24
            · exact ok_root_7_10_7_b10_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9433)
            · exact ok_root_7_10_7_b10_b26
            · exact ok_root_7_10_7_b10_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9500)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9467)
            · exact ok_root_7_10_7_b10_b28
            · exact ok_root_7_10_7_b10_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9522)
            · exact ok_root_7_10_7_b10_b30
            · exact ok_root_7_10_7_b10_b31

private theorem ok_root_7_10_7_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_8.r.v).add T3_7.l.v).add T4_10.r.v).add T5_7.r.v) T1_1.l T2_8.r T3_7.l T4_10.r T5_7.r suffix9545 = some suffix9555 := by decide +kernel

private theorem ok_root_7_10_7_b12_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.r.l.v).add T3_7.r.l.v).add T4_10.l.l.v).add T5_7.l.l.v) T1_1.l.l T2_8.r.l T3_7.r.l T4_10.l.l T5_7.l.l suffix9556 = some suffix9589 := by decide +kernel

private theorem ok_root_7_10_7_b12_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.r.l.v).add T3_7.r.l.v).add T4_10.l.l.v).add T5_7.l.r.v) T1_1.l.l T2_8.r.l T3_7.r.l T4_10.l.l T5_7.l.r suffix9589 = some suffix9617 := by decide +kernel

private theorem ok_root_7_10_7_b12_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.r.l.v).add T3_7.r.l.v).add T4_10.l.r.v).add T5_7.l.l.v) T1_1.l.l T2_8.r.l T3_7.r.l T4_10.l.r T5_7.l.l suffix9617 = some suffix9650 := by decide +kernel

private theorem ok_root_7_10_7_b12_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.r.l.v).add T3_7.r.l.v).add T4_10.l.r.v).add T5_7.l.r.v) T1_1.l.l T2_8.r.l T3_7.r.l T4_10.l.r T5_7.l.r suffix9650 = some suffix9683 := by decide +kernel

private theorem ok_root_7_10_7_b12_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.r.l.v).add T3_7.r.r.v).add T4_10.l.l.v).add T5_7.l.l.v) T1_1.l.l T2_8.r.l T3_7.r.r T4_10.l.l T5_7.l.l suffix9683 = some suffix9714 := by decide +kernel

private theorem ok_root_7_10_7_b12_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.r.l.v).add T3_7.r.r.v).add T4_10.l.l.v).add T5_7.l.r.v) T1_1.l.l T2_8.r.l T3_7.r.r T4_10.l.l T5_7.l.r suffix9714 = some suffix9715 := by decide +kernel

private theorem ok_root_7_10_7_b12_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.r.l.v).add T3_7.r.r.v).add T4_10.l.r.v).add T5_7.l.l.v) T1_1.l.l T2_8.r.l T3_7.r.r T4_10.l.r T5_7.l.l suffix9715 = some suffix9748 := by decide +kernel

private theorem ok_root_7_10_7_b12_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.r.l.v).add T3_7.r.r.v).add T4_10.l.r.v).add T5_7.l.r.v) T1_1.l.l T2_8.r.l T3_7.r.r T4_10.l.r T5_7.l.r suffix9748 = some suffix9772 := by decide +kernel

private theorem ok_root_7_10_7_b12_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.r.r.v).add T3_7.r.l.v).add T4_10.l.l.v).add T5_7.l.l.v) T1_1.l.l T2_8.r.r T3_7.r.l T4_10.l.l T5_7.l.l suffix9772 = some suffix9805 := by decide +kernel

private theorem ok_root_7_10_7_b12_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.r.r.v).add T3_7.r.l.v).add T4_10.l.l.v).add T5_7.l.r.v) T1_1.l.l T2_8.r.r T3_7.r.l T4_10.l.l T5_7.l.r suffix9805 = some suffix9829 := by decide +kernel

private theorem ok_root_7_10_7_b12_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.r.r.v).add T3_7.r.l.v).add T4_10.l.r.v).add T5_7.l.l.v) T1_1.l.l T2_8.r.r T3_7.r.l T4_10.l.r T5_7.l.l suffix9829 = some suffix9862 := by decide +kernel

private theorem ok_root_7_10_7_b12_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.r.r.v).add T3_7.r.l.v).add T4_10.l.r.v).add T5_7.l.r.v) T1_1.l.l T2_8.r.r T3_7.r.l T4_10.l.r T5_7.l.r suffix9862 = some suffix9895 := by decide +kernel

private theorem ok_root_7_10_7_b12_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.r.r.v).add T3_7.r.r.v).add T4_10.l.l.v).add T5_7.l.l.v) T1_1.l.l T2_8.r.r T3_7.r.r T4_10.l.l T5_7.l.l suffix9895 = some suffix9918 := by decide +kernel

private theorem ok_root_7_10_7_b12_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.r.r.v).add T3_7.r.r.v).add T4_10.l.l.v).add T5_7.l.r.v) T1_1.l.l T2_8.r.r T3_7.r.r T4_10.l.l T5_7.l.r suffix9918 = some suffix9928 := by decide +kernel

private theorem ok_root_7_10_7_b12_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.r.r.v).add T3_7.r.r.v).add T4_10.l.r.v).add T5_7.l.l.v) T1_1.l.l T2_8.r.r T3_7.r.r T4_10.l.r T5_7.l.l suffix9928 = some suffix9961 := by decide +kernel

private theorem ok_root_7_10_7_b12_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.r.r.v).add T3_7.r.r.v).add T4_10.l.r.v).add T5_7.l.r.v) T1_1.l.l T2_8.r.r T3_7.r.r T4_10.l.r T5_7.l.r suffix9961 = some suffix9981 := by decide +kernel

private theorem ok_root_7_10_7_b12_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_8.r.l.v).add T3_7.r.l.v).add T4_10.l.l.v).add T5_7.l.l.v) T1_1.l.r T2_8.r.l T3_7.r.l T4_10.l.l T5_7.l.l suffix9981 = some suffix10014 := by decide +kernel

private theorem ok_root_7_10_7_b12_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_8.r.l.v).add T3_7.r.l.v).add T4_10.l.l.v).add T5_7.l.r.v) T1_1.l.r T2_8.r.l T3_7.r.l T4_10.l.l T5_7.l.r suffix10014 = some suffix10047 := by decide +kernel

private theorem ok_root_7_10_7_b12_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_8.r.l.v).add T3_7.r.l.v).add T4_10.l.r.v).add T5_7.l.l.v) T1_1.l.r T2_8.r.l T3_7.r.l T4_10.l.r T5_7.l.l suffix10047 = some suffix10080 := by decide +kernel

private theorem ok_root_7_10_7_b12_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_8.r.l.v).add T3_7.r.l.v).add T4_10.l.r.v).add T5_7.l.r.v) T1_1.l.r T2_8.r.l T3_7.r.l T4_10.l.r T5_7.l.r suffix10080 = some suffix10113 := by decide +kernel

private theorem ok_root_7_10_7_b12_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_8.r.l.v).add T3_7.r.r.v).add T4_10.l.l.v).add T5_7.l.l.v) T1_1.l.r T2_8.r.l T3_7.r.r T4_10.l.l T5_7.l.l suffix10113 = some suffix10146 := by decide +kernel

private theorem ok_root_7_10_7_b12_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_8.r.l.v).add T3_7.r.r.v).add T4_10.l.l.v).add T5_7.l.r.v) T1_1.l.r T2_8.r.l T3_7.r.r T4_10.l.l T5_7.l.r suffix10146 = some suffix10175 := by decide +kernel

private theorem ok_root_7_10_7_b12_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_8.r.l.v).add T3_7.r.r.v).add T4_10.l.r.v).add T5_7.l.l.v) T1_1.l.r T2_8.r.l T3_7.r.r T4_10.l.r T5_7.l.l suffix10175 = some suffix10208 := by decide +kernel

private theorem ok_root_7_10_7_b12_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_8.r.l.v).add T3_7.r.r.v).add T4_10.l.r.v).add T5_7.l.r.v) T1_1.l.r T2_8.r.l T3_7.r.r T4_10.l.r T5_7.l.r suffix10208 = some suffix10241 := by decide +kernel

private theorem ok_root_7_10_7_b12_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_8.r.r.v).add T3_7.r.l.v).add T4_10.l.l.v).add T5_7.l.l.v) T1_1.l.r T2_8.r.r T3_7.r.l T4_10.l.l T5_7.l.l suffix10241 = some suffix10274 := by decide +kernel

private theorem ok_root_7_10_7_b12_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_8.r.r.v).add T3_7.r.l.v).add T4_10.l.l.v).add T5_7.l.r.v) T1_1.l.r T2_8.r.r T3_7.r.l T4_10.l.l T5_7.l.r suffix10274 = some suffix10307 := by decide +kernel

private theorem ok_root_7_10_7_b12_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_8.r.r.v).add T3_7.r.l.v).add T4_10.l.r.v).add T5_7.l.l.v) T1_1.l.r T2_8.r.r T3_7.r.l T4_10.l.r T5_7.l.l suffix10307 = some suffix10340 := by decide +kernel

private theorem ok_root_7_10_7_b12_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_8.r.r.v).add T3_7.r.l.v).add T4_10.l.r.v).add T5_7.l.r.v) T1_1.l.r T2_8.r.r T3_7.r.l T4_10.l.r T5_7.l.r suffix10340 = some suffix10373 := by decide +kernel

private theorem ok_root_7_10_7_b12_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_8.r.r.v).add T3_7.r.r.v).add T4_10.l.l.v).add T5_7.l.l.v) T1_1.l.r T2_8.r.r T3_7.r.r T4_10.l.l T5_7.l.l suffix10373 = some suffix10406 := by decide +kernel

private theorem ok_root_7_10_7_b12_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_8.r.r.v).add T3_7.r.r.v).add T4_10.l.l.v).add T5_7.l.r.v) T1_1.l.r T2_8.r.r T3_7.r.r T4_10.l.l T5_7.l.r suffix10406 = some suffix10435 := by decide +kernel

private theorem ok_root_7_10_7_b12_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_8.r.r.v).add T3_7.r.r.v).add T4_10.l.r.v).add T5_7.l.l.v) T1_1.l.r T2_8.r.r T3_7.r.r T4_10.l.r T5_7.l.l suffix10435 = some suffix10468 := by decide +kernel

private theorem ok_root_7_10_7_b12_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_8.r.r.v).add T3_7.r.r.v).add T4_10.l.r.v).add T5_7.l.r.v) T1_1.l.r T2_8.r.r T3_7.r.r T4_10.l.r T5_7.l.r suffix10468 = some suffix10501 := by decide +kernel

private theorem ok_root_7_10_7_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_8.r.v).add T3_7.r.v).add T4_10.l.v).add T5_7.l.v) T1_1.l T2_8.r T3_7.r T4_10.l T5_7.l suffix9555 = some suffix10501 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_1.l T2_8.r T3_7.r T4_10.l T5_7.l suffix9556 = some suffix10501
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9981)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9772)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9683)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9617)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9589)
            · exact ok_root_7_10_7_b12_b0
            · exact ok_root_7_10_7_b12_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9650)
            · exact ok_root_7_10_7_b12_b2
            · exact ok_root_7_10_7_b12_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9715)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9714)
            · exact ok_root_7_10_7_b12_b4
            · exact ok_root_7_10_7_b12_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9748)
            · exact ok_root_7_10_7_b12_b6
            · exact ok_root_7_10_7_b12_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9895)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9829)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9805)
            · exact ok_root_7_10_7_b12_b8
            · exact ok_root_7_10_7_b12_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9862)
            · exact ok_root_7_10_7_b12_b10
            · exact ok_root_7_10_7_b12_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9928)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9918)
            · exact ok_root_7_10_7_b12_b12
            · exact ok_root_7_10_7_b12_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9961)
            · exact ok_root_7_10_7_b12_b14
            · exact ok_root_7_10_7_b12_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10241)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10113)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10047)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10014)
            · exact ok_root_7_10_7_b12_b16
            · exact ok_root_7_10_7_b12_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10080)
            · exact ok_root_7_10_7_b12_b18
            · exact ok_root_7_10_7_b12_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10175)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10146)
            · exact ok_root_7_10_7_b12_b20
            · exact ok_root_7_10_7_b12_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10208)
            · exact ok_root_7_10_7_b12_b22
            · exact ok_root_7_10_7_b12_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10373)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10307)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10274)
            · exact ok_root_7_10_7_b12_b24
            · exact ok_root_7_10_7_b12_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10340)
            · exact ok_root_7_10_7_b12_b26
            · exact ok_root_7_10_7_b12_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10435)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10406)
            · exact ok_root_7_10_7_b12_b28
            · exact ok_root_7_10_7_b12_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10468)
            · exact ok_root_7_10_7_b12_b30
            · exact ok_root_7_10_7_b12_b31

private theorem ok_root_7_10_7_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_8.r.v).add T3_7.r.v).add T4_10.l.v).add T5_7.r.v) T1_1.l T2_8.r T3_7.r T4_10.l T5_7.r suffix10501 = some suffix10572 := by decide +kernel

private theorem ok_root_7_10_7_b14_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.r.l.v).add T3_7.r.l.v).add T4_10.r.l.v).add T5_7.l.l.v) T1_1.l.l T2_8.r.l T3_7.r.l T4_10.r.l T5_7.l.l suffix10573 = some suffix10606 := by decide +kernel

private theorem ok_root_7_10_7_b14_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.r.l.v).add T3_7.r.l.v).add T4_10.r.l.v).add T5_7.l.r.v) T1_1.l.l T2_8.r.l T3_7.r.l T4_10.r.l T5_7.l.r suffix10606 = some suffix10639 := by decide +kernel

private theorem ok_root_7_10_7_b14_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.r.l.v).add T3_7.r.l.v).add T4_10.r.r.v).add T5_7.l.l.v) T1_1.l.l T2_8.r.l T3_7.r.l T4_10.r.r T5_7.l.l suffix10639 = some suffix10672 := by decide +kernel

private theorem ok_root_7_10_7_b14_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.r.l.v).add T3_7.r.l.v).add T4_10.r.r.v).add T5_7.l.r.v) T1_1.l.l T2_8.r.l T3_7.r.l T4_10.r.r T5_7.l.r suffix10672 = some suffix10695 := by decide +kernel

private theorem ok_root_7_10_7_b14_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.r.l.v).add T3_7.r.r.v).add T4_10.r.l.v).add T5_7.l.l.v) T1_1.l.l T2_8.r.l T3_7.r.r T4_10.r.l T5_7.l.l suffix10695 = some suffix10728 := by decide +kernel

private theorem ok_root_7_10_7_b14_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.r.l.v).add T3_7.r.r.v).add T4_10.r.l.v).add T5_7.l.r.v) T1_1.l.l T2_8.r.l T3_7.r.r T4_10.r.l T5_7.l.r suffix10728 = some suffix10752 := by decide +kernel

private theorem ok_root_7_10_7_b14_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.r.l.v).add T3_7.r.r.v).add T4_10.r.r.v).add T5_7.l.l.v) T1_1.l.l T2_8.r.l T3_7.r.r T4_10.r.r T5_7.l.l suffix10752 = some suffix10769 := by decide +kernel

private theorem ok_root_7_10_7_b14_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.r.l.v).add T3_7.r.r.v).add T4_10.r.r.v).add T5_7.l.r.v) T1_1.l.l T2_8.r.l T3_7.r.r T4_10.r.r T5_7.l.r suffix10769 = some suffix10770 := by decide +kernel

private theorem ok_root_7_10_7_b14_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.r.r.v).add T3_7.r.l.v).add T4_10.r.l.v).add T5_7.l.l.v) T1_1.l.l T2_8.r.r T3_7.r.l T4_10.r.l T5_7.l.l suffix10770 = some suffix10803 := by decide +kernel

private theorem ok_root_7_10_7_b14_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.r.r.v).add T3_7.r.l.v).add T4_10.r.l.v).add T5_7.l.r.v) T1_1.l.l T2_8.r.r T3_7.r.l T4_10.r.l T5_7.l.r suffix10803 = some suffix10836 := by decide +kernel

private theorem ok_root_7_10_7_b14_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.r.r.v).add T3_7.r.l.v).add T4_10.r.r.v).add T5_7.l.l.v) T1_1.l.l T2_8.r.r T3_7.r.l T4_10.r.r T5_7.l.l suffix10836 = some suffix10866 := by decide +kernel

private theorem ok_root_7_10_7_b14_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.r.r.v).add T3_7.r.l.v).add T4_10.r.r.v).add T5_7.l.r.v) T1_1.l.l T2_8.r.r T3_7.r.l T4_10.r.r T5_7.l.r suffix10866 = some suffix10895 := by decide +kernel

private theorem ok_root_7_10_7_b14_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.r.r.v).add T3_7.r.r.v).add T4_10.r.l.v).add T5_7.l.l.v) T1_1.l.l T2_8.r.r T3_7.r.r T4_10.r.l T5_7.l.l suffix10895 = some suffix10927 := by decide +kernel

private theorem ok_root_7_10_7_b14_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.r.r.v).add T3_7.r.r.v).add T4_10.r.l.v).add T5_7.l.r.v) T1_1.l.l T2_8.r.r T3_7.r.r T4_10.r.l T5_7.l.r suffix10927 = some suffix10955 := by decide +kernel

private theorem ok_root_7_10_7_b14_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.r.r.v).add T3_7.r.r.v).add T4_10.r.r.v).add T5_7.l.l.v) T1_1.l.l T2_8.r.r T3_7.r.r T4_10.r.r T5_7.l.l suffix10955 = some suffix10972 := by decide +kernel

private theorem ok_root_7_10_7_b14_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_8.r.r.v).add T3_7.r.r.v).add T4_10.r.r.v).add T5_7.l.r.v) T1_1.l.l T2_8.r.r T3_7.r.r T4_10.r.r T5_7.l.r suffix10972 = some suffix10989 := by decide +kernel

private theorem ok_root_7_10_7_b14_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_8.r.l.v).add T3_7.r.l.v).add T4_10.r.l.v).add T5_7.l.l.v) T1_1.l.r T2_8.r.l T3_7.r.l T4_10.r.l T5_7.l.l suffix10989 = some suffix11022 := by decide +kernel

private theorem ok_root_7_10_7_b14_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_8.r.l.v).add T3_7.r.l.v).add T4_10.r.l.v).add T5_7.l.r.v) T1_1.l.r T2_8.r.l T3_7.r.l T4_10.r.l T5_7.l.r suffix11022 = some suffix11055 := by decide +kernel

private theorem ok_root_7_10_7_b14_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_8.r.l.v).add T3_7.r.l.v).add T4_10.r.r.v).add T5_7.l.l.v) T1_1.l.r T2_8.r.l T3_7.r.l T4_10.r.r T5_7.l.l suffix11055 = some suffix11087 := by decide +kernel

private theorem ok_root_7_10_7_b14_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_8.r.l.v).add T3_7.r.l.v).add T4_10.r.r.v).add T5_7.l.r.v) T1_1.l.r T2_8.r.l T3_7.r.l T4_10.r.r T5_7.l.r suffix11087 = some suffix11113 := by decide +kernel

private theorem ok_root_7_10_7_b14_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_8.r.l.v).add T3_7.r.r.v).add T4_10.r.l.v).add T5_7.l.l.v) T1_1.l.r T2_8.r.l T3_7.r.r T4_10.r.l T5_7.l.l suffix11113 = some suffix11146 := by decide +kernel

private theorem ok_root_7_10_7_b14_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_8.r.l.v).add T3_7.r.r.v).add T4_10.r.l.v).add T5_7.l.r.v) T1_1.l.r T2_8.r.l T3_7.r.r T4_10.r.l T5_7.l.r suffix11146 = some suffix11179 := by decide +kernel

private theorem ok_root_7_10_7_b14_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_8.r.l.v).add T3_7.r.r.v).add T4_10.r.r.v).add T5_7.l.l.v) T1_1.l.r T2_8.r.l T3_7.r.r T4_10.r.r T5_7.l.l suffix11179 = some suffix11206 := by decide +kernel

private theorem ok_root_7_10_7_b14_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_8.r.l.v).add T3_7.r.r.v).add T4_10.r.r.v).add T5_7.l.r.v) T1_1.l.r T2_8.r.l T3_7.r.r T4_10.r.r T5_7.l.r suffix11206 = some suffix11227 := by decide +kernel

private theorem ok_root_7_10_7_b14_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_8.r.r.v).add T3_7.r.l.v).add T4_10.r.l.v).add T5_7.l.l.v) T1_1.l.r T2_8.r.r T3_7.r.l T4_10.r.l T5_7.l.l suffix11227 = some suffix11260 := by decide +kernel

private theorem ok_root_7_10_7_b14_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_8.r.r.v).add T3_7.r.l.v).add T4_10.r.l.v).add T5_7.l.r.v) T1_1.l.r T2_8.r.r T3_7.r.l T4_10.r.l T5_7.l.r suffix11260 = some suffix11293 := by decide +kernel

private theorem ok_root_7_10_7_b14_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_8.r.r.v).add T3_7.r.l.v).add T4_10.r.r.v).add T5_7.l.l.v) T1_1.l.r T2_8.r.r T3_7.r.l T4_10.r.r T5_7.l.l suffix11293 = some suffix11326 := by decide +kernel

private theorem ok_root_7_10_7_b14_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_8.r.r.v).add T3_7.r.l.v).add T4_10.r.r.v).add T5_7.l.r.v) T1_1.l.r T2_8.r.r T3_7.r.l T4_10.r.r T5_7.l.r suffix11326 = some suffix11359 := by decide +kernel

private theorem ok_root_7_10_7_b14_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_8.r.r.v).add T3_7.r.r.v).add T4_10.r.l.v).add T5_7.l.l.v) T1_1.l.r T2_8.r.r T3_7.r.r T4_10.r.l T5_7.l.l suffix11359 = some suffix11392 := by decide +kernel

private theorem ok_root_7_10_7_b14_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_8.r.r.v).add T3_7.r.r.v).add T4_10.r.l.v).add T5_7.l.r.v) T1_1.l.r T2_8.r.r T3_7.r.r T4_10.r.l T5_7.l.r suffix11392 = some suffix11425 := by decide +kernel

private theorem ok_root_7_10_7_b14_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_8.r.r.v).add T3_7.r.r.v).add T4_10.r.r.v).add T5_7.l.l.v) T1_1.l.r T2_8.r.r T3_7.r.r T4_10.r.r T5_7.l.l suffix11425 = some suffix11457 := by decide +kernel

private theorem ok_root_7_10_7_b14_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_8.r.r.v).add T3_7.r.r.v).add T4_10.r.r.v).add T5_7.l.r.v) T1_1.l.r T2_8.r.r T3_7.r.r T4_10.r.r T5_7.l.r suffix11457 = some suffix11490 := by decide +kernel

private theorem ok_root_7_10_7_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_8.r.v).add T3_7.r.v).add T4_10.r.v).add T5_7.l.v) T1_1.l T2_8.r T3_7.r T4_10.r T5_7.l suffix10572 = some suffix11490 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_1.l T2_8.r T3_7.r T4_10.r T5_7.l suffix10573 = some suffix11490
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10989)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10770)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10695)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10639)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10606)
            · exact ok_root_7_10_7_b14_b0
            · exact ok_root_7_10_7_b14_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10672)
            · exact ok_root_7_10_7_b14_b2
            · exact ok_root_7_10_7_b14_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10752)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10728)
            · exact ok_root_7_10_7_b14_b4
            · exact ok_root_7_10_7_b14_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10769)
            · exact ok_root_7_10_7_b14_b6
            · exact ok_root_7_10_7_b14_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10895)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10836)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10803)
            · exact ok_root_7_10_7_b14_b8
            · exact ok_root_7_10_7_b14_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10866)
            · exact ok_root_7_10_7_b14_b10
            · exact ok_root_7_10_7_b14_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10955)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10927)
            · exact ok_root_7_10_7_b14_b12
            · exact ok_root_7_10_7_b14_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10972)
            · exact ok_root_7_10_7_b14_b14
            · exact ok_root_7_10_7_b14_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11227)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11113)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11055)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11022)
            · exact ok_root_7_10_7_b14_b16
            · exact ok_root_7_10_7_b14_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11087)
            · exact ok_root_7_10_7_b14_b18
            · exact ok_root_7_10_7_b14_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11179)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11146)
            · exact ok_root_7_10_7_b14_b20
            · exact ok_root_7_10_7_b14_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11206)
            · exact ok_root_7_10_7_b14_b22
            · exact ok_root_7_10_7_b14_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11359)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11293)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11260)
            · exact ok_root_7_10_7_b14_b24
            · exact ok_root_7_10_7_b14_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11326)
            · exact ok_root_7_10_7_b14_b26
            · exact ok_root_7_10_7_b14_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11425)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11392)
            · exact ok_root_7_10_7_b14_b28
            · exact ok_root_7_10_7_b14_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11457)
            · exact ok_root_7_10_7_b14_b30
            · exact ok_root_7_10_7_b14_b31

private theorem ok_root_7_10_7_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_8.r.v).add T3_7.r.v).add T4_10.r.v).add T5_7.r.v) T1_1.l T2_8.r T3_7.r T4_10.r T5_7.r suffix11490 = some suffix11592 := by decide +kernel

private theorem ok_root_7_10_7_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_8.l.v).add T3_7.l.v).add T4_10.l.v).add T5_7.l.v) T1_1.r T2_8.l T3_7.l T4_10.l T5_7.l suffix11592 = some suffix11664 := by decide +kernel

private theorem ok_root_7_10_7_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_8.l.v).add T3_7.l.v).add T4_10.l.v).add T5_7.r.v) T1_1.r T2_8.l T3_7.l T4_10.l T5_7.r suffix11664 = some suffix11665 := by decide +kernel

private theorem ok_root_7_10_7_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_8.l.v).add T3_7.l.v).add T4_10.r.v).add T5_7.l.v) T1_1.r T2_8.l T3_7.l T4_10.r T5_7.l suffix11665 = some suffix11668 := by decide +kernel

private theorem ok_root_7_10_7_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_8.l.v).add T3_7.l.v).add T4_10.r.v).add T5_7.r.v) T1_1.r T2_8.l T3_7.l T4_10.r T5_7.r suffix11668 = some suffix11668 := by decide +kernel

private theorem ok_root_7_10_7_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_8.l.v).add T3_7.r.v).add T4_10.l.v).add T5_7.l.v) T1_1.r T2_8.l T3_7.r T4_10.l T5_7.l suffix11668 = some suffix11841 := by decide +kernel

private theorem ok_root_7_10_7_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_8.l.v).add T3_7.r.v).add T4_10.l.v).add T5_7.r.v) T1_1.r T2_8.l T3_7.r T4_10.l T5_7.r suffix11841 = some suffix11844 := by decide +kernel

private theorem ok_root_7_10_7_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_8.l.v).add T3_7.r.v).add T4_10.r.v).add T5_7.l.v) T1_1.r T2_8.l T3_7.r T4_10.r T5_7.l suffix11844 = some suffix11876 := by decide +kernel

private theorem ok_root_7_10_7_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_8.l.v).add T3_7.r.v).add T4_10.r.v).add T5_7.r.v) T1_1.r T2_8.l T3_7.r T4_10.r T5_7.r suffix11876 = some suffix11877 := by decide +kernel

private theorem ok_root_7_10_7_b24_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_8.r.l.v).add T3_7.l.l.v).add T4_10.l.l.v).add T5_7.l.l.v) T1_1.r.l T2_8.r.l T3_7.l.l T4_10.l.l T5_7.l.l suffix11878 = some suffix11879 := by decide +kernel

private theorem ok_root_7_10_7_b24_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_8.r.l.v).add T3_7.l.l.v).add T4_10.l.l.v).add T5_7.l.r.v) T1_1.r.l T2_8.r.l T3_7.l.l T4_10.l.l T5_7.l.r suffix11879 = some suffix11880 := by decide +kernel

private theorem ok_root_7_10_7_b24_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_8.r.l.v).add T3_7.l.l.v).add T4_10.l.r.v).add T5_7.l.l.v) T1_1.r.l T2_8.r.l T3_7.l.l T4_10.l.r T5_7.l.l suffix11880 = some suffix11881 := by decide +kernel

private theorem ok_root_7_10_7_b24_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_8.r.l.v).add T3_7.l.l.v).add T4_10.l.r.v).add T5_7.l.r.v) T1_1.r.l T2_8.r.l T3_7.l.l T4_10.l.r T5_7.l.r suffix11881 = some suffix11882 := by decide +kernel

private theorem ok_root_7_10_7_b24_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_8.r.l.v).add T3_7.l.r.v).add T4_10.l.l.v).add T5_7.l.l.v) T1_1.r.l T2_8.r.l T3_7.l.r T4_10.l.l T5_7.l.l suffix11882 = some suffix11915 := by decide +kernel

private theorem ok_root_7_10_7_b24_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_8.r.l.v).add T3_7.l.r.v).add T4_10.l.l.v).add T5_7.l.r.v) T1_1.r.l T2_8.r.l T3_7.l.r T4_10.l.l T5_7.l.r suffix11915 = some suffix11946 := by decide +kernel

private theorem ok_root_7_10_7_b24_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_8.r.l.v).add T3_7.l.r.v).add T4_10.l.r.v).add T5_7.l.l.v) T1_1.r.l T2_8.r.l T3_7.l.r T4_10.l.r T5_7.l.l suffix11946 = some suffix11979 := by decide +kernel

private theorem ok_root_7_10_7_b24_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_8.r.l.v).add T3_7.l.r.v).add T4_10.l.r.v).add T5_7.l.r.v) T1_1.r.l T2_8.r.l T3_7.l.r T4_10.l.r T5_7.l.r suffix11979 = some suffix12010 := by decide +kernel

private theorem ok_root_7_10_7_b24_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_8.r.r.v).add T3_7.l.l.v).add T4_10.l.l.v).add T5_7.l.l.v) T1_1.r.l T2_8.r.r T3_7.l.l T4_10.l.l T5_7.l.l suffix12010 = some suffix12011 := by decide +kernel

private theorem ok_root_7_10_7_b24_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_8.r.r.v).add T3_7.l.l.v).add T4_10.l.l.v).add T5_7.l.r.v) T1_1.r.l T2_8.r.r T3_7.l.l T4_10.l.l T5_7.l.r suffix12011 = some suffix12012 := by decide +kernel

private theorem ok_root_7_10_7_b24_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_8.r.r.v).add T3_7.l.l.v).add T4_10.l.r.v).add T5_7.l.l.v) T1_1.r.l T2_8.r.r T3_7.l.l T4_10.l.r T5_7.l.l suffix12012 = some suffix12013 := by decide +kernel

private theorem ok_root_7_10_7_b24_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_8.r.r.v).add T3_7.l.l.v).add T4_10.l.r.v).add T5_7.l.r.v) T1_1.r.l T2_8.r.r T3_7.l.l T4_10.l.r T5_7.l.r suffix12013 = some suffix12014 := by decide +kernel

private theorem ok_root_7_10_7_b24_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_8.r.r.v).add T3_7.l.r.v).add T4_10.l.l.v).add T5_7.l.l.v) T1_1.r.l T2_8.r.r T3_7.l.r T4_10.l.l T5_7.l.l suffix12014 = some suffix12046 := by decide +kernel

private theorem ok_root_7_10_7_b24_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_8.r.r.v).add T3_7.l.r.v).add T4_10.l.l.v).add T5_7.l.r.v) T1_1.r.l T2_8.r.r T3_7.l.r T4_10.l.l T5_7.l.r suffix12046 = some suffix12078 := by decide +kernel

private theorem ok_root_7_10_7_b24_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_8.r.r.v).add T3_7.l.r.v).add T4_10.l.r.v).add T5_7.l.l.v) T1_1.r.l T2_8.r.r T3_7.l.r T4_10.l.r T5_7.l.l suffix12078 = some suffix12109 := by decide +kernel

private theorem ok_root_7_10_7_b24_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_8.r.r.v).add T3_7.l.r.v).add T4_10.l.r.v).add T5_7.l.r.v) T1_1.r.l T2_8.r.r T3_7.l.r T4_10.l.r T5_7.l.r suffix12109 = some suffix12142 := by decide +kernel

private theorem ok_root_7_10_7_b24_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_8.r.l.v).add T3_7.l.l.v).add T4_10.l.l.v).add T5_7.l.l.v) T1_1.r.r T2_8.r.l T3_7.l.l T4_10.l.l T5_7.l.l suffix12142 = some suffix12143 := by decide +kernel

private theorem ok_root_7_10_7_b24_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_8.r.l.v).add T3_7.l.l.v).add T4_10.l.l.v).add T5_7.l.r.v) T1_1.r.r T2_8.r.l T3_7.l.l T4_10.l.l T5_7.l.r suffix12143 = some suffix12143 := by decide +kernel

private theorem ok_root_7_10_7_b24_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_8.r.l.v).add T3_7.l.l.v).add T4_10.l.r.v).add T5_7.l.l.v) T1_1.r.r T2_8.r.l T3_7.l.l T4_10.l.r T5_7.l.l suffix12143 = some suffix12143 := by decide +kernel

private theorem ok_root_7_10_7_b24_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_8.r.l.v).add T3_7.l.l.v).add T4_10.l.r.v).add T5_7.l.r.v) T1_1.r.r T2_8.r.l T3_7.l.l T4_10.l.r T5_7.l.r suffix12143 = some suffix12143 := by decide +kernel

private theorem ok_root_7_10_7_b24_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_8.r.l.v).add T3_7.l.r.v).add T4_10.l.l.v).add T5_7.l.l.v) T1_1.r.r T2_8.r.l T3_7.l.r T4_10.l.l T5_7.l.l suffix12143 = some suffix12144 := by decide +kernel

private theorem ok_root_7_10_7_b24_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_8.r.l.v).add T3_7.l.r.v).add T4_10.l.l.v).add T5_7.l.r.v) T1_1.r.r T2_8.r.l T3_7.l.r T4_10.l.l T5_7.l.r suffix12144 = some suffix12155 := by decide +kernel

private theorem ok_root_7_10_7_b24_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_8.r.l.v).add T3_7.l.r.v).add T4_10.l.r.v).add T5_7.l.l.v) T1_1.r.r T2_8.r.l T3_7.l.r T4_10.l.r T5_7.l.l suffix12155 = some suffix12156 := by decide +kernel

private theorem ok_root_7_10_7_b24_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_8.r.l.v).add T3_7.l.r.v).add T4_10.l.r.v).add T5_7.l.r.v) T1_1.r.r T2_8.r.l T3_7.l.r T4_10.l.r T5_7.l.r suffix12156 = some suffix12157 := by decide +kernel

private theorem ok_root_7_10_7_b24_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_8.r.r.v).add T3_7.l.l.v).add T4_10.l.l.v).add T5_7.l.l.v) T1_1.r.r T2_8.r.r T3_7.l.l T4_10.l.l T5_7.l.l suffix12157 = some suffix12157 := by decide +kernel

private theorem ok_root_7_10_7_b24_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_8.r.r.v).add T3_7.l.l.v).add T4_10.l.l.v).add T5_7.l.r.v) T1_1.r.r T2_8.r.r T3_7.l.l T4_10.l.l T5_7.l.r suffix12157 = some suffix12157 := by decide +kernel

private theorem ok_root_7_10_7_b24_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_8.r.r.v).add T3_7.l.l.v).add T4_10.l.r.v).add T5_7.l.l.v) T1_1.r.r T2_8.r.r T3_7.l.l T4_10.l.r T5_7.l.l suffix12157 = some suffix12157 := by decide +kernel

private theorem ok_root_7_10_7_b24_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_8.r.r.v).add T3_7.l.l.v).add T4_10.l.r.v).add T5_7.l.r.v) T1_1.r.r T2_8.r.r T3_7.l.l T4_10.l.r T5_7.l.r suffix12157 = some suffix12157 := by decide +kernel

private theorem ok_root_7_10_7_b24_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_8.r.r.v).add T3_7.l.r.v).add T4_10.l.l.v).add T5_7.l.l.v) T1_1.r.r T2_8.r.r T3_7.l.r T4_10.l.l T5_7.l.l suffix12157 = some suffix12167 := by decide +kernel

private theorem ok_root_7_10_7_b24_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_8.r.r.v).add T3_7.l.r.v).add T4_10.l.l.v).add T5_7.l.r.v) T1_1.r.r T2_8.r.r T3_7.l.r T4_10.l.l T5_7.l.r suffix12167 = some suffix12168 := by decide +kernel

private theorem ok_root_7_10_7_b24_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_8.r.r.v).add T3_7.l.r.v).add T4_10.l.r.v).add T5_7.l.l.v) T1_1.r.r T2_8.r.r T3_7.l.r T4_10.l.r T5_7.l.l suffix12168 = some suffix12177 := by decide +kernel

private theorem ok_root_7_10_7_b24_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_8.r.r.v).add T3_7.l.r.v).add T4_10.l.r.v).add T5_7.l.r.v) T1_1.r.r T2_8.r.r T3_7.l.r T4_10.l.r T5_7.l.r suffix12177 = some suffix12178 := by decide +kernel

private theorem ok_root_7_10_7_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_8.r.v).add T3_7.l.v).add T4_10.l.v).add T5_7.l.v) T1_1.r T2_8.r T3_7.l T4_10.l T5_7.l suffix11877 = some suffix12178 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_1.r T2_8.r T3_7.l T4_10.l T5_7.l suffix11878 = some suffix12178
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12142)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12010)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11882)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11880)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11879)
            · exact ok_root_7_10_7_b24_b0
            · exact ok_root_7_10_7_b24_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11881)
            · exact ok_root_7_10_7_b24_b2
            · exact ok_root_7_10_7_b24_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11946)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11915)
            · exact ok_root_7_10_7_b24_b4
            · exact ok_root_7_10_7_b24_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11979)
            · exact ok_root_7_10_7_b24_b6
            · exact ok_root_7_10_7_b24_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12014)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12012)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12011)
            · exact ok_root_7_10_7_b24_b8
            · exact ok_root_7_10_7_b24_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12013)
            · exact ok_root_7_10_7_b24_b10
            · exact ok_root_7_10_7_b24_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12078)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12046)
            · exact ok_root_7_10_7_b24_b12
            · exact ok_root_7_10_7_b24_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12109)
            · exact ok_root_7_10_7_b24_b14
            · exact ok_root_7_10_7_b24_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12157)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12143)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12143)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12143)
            · exact ok_root_7_10_7_b24_b16
            · exact ok_root_7_10_7_b24_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12143)
            · exact ok_root_7_10_7_b24_b18
            · exact ok_root_7_10_7_b24_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12155)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12144)
            · exact ok_root_7_10_7_b24_b20
            · exact ok_root_7_10_7_b24_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12156)
            · exact ok_root_7_10_7_b24_b22
            · exact ok_root_7_10_7_b24_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12157)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12157)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12157)
            · exact ok_root_7_10_7_b24_b24
            · exact ok_root_7_10_7_b24_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12157)
            · exact ok_root_7_10_7_b24_b26
            · exact ok_root_7_10_7_b24_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12168)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12167)
            · exact ok_root_7_10_7_b24_b28
            · exact ok_root_7_10_7_b24_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12177)
            · exact ok_root_7_10_7_b24_b30
            · exact ok_root_7_10_7_b24_b31

private theorem ok_root_7_10_7_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_8.r.v).add T3_7.l.v).add T4_10.l.v).add T5_7.r.v) T1_1.r T2_8.r T3_7.l T4_10.l T5_7.r suffix12178 = some suffix12187 := by decide +kernel

private theorem ok_root_7_10_7_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_8.r.v).add T3_7.l.v).add T4_10.r.v).add T5_7.l.v) T1_1.r T2_8.r T3_7.l T4_10.r T5_7.l suffix12187 = some suffix12305 := by decide +kernel

private theorem ok_root_7_10_7_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_8.r.v).add T3_7.l.v).add T4_10.r.v).add T5_7.r.v) T1_1.r T2_8.r T3_7.l T4_10.r T5_7.r suffix12305 = some suffix12310 := by decide +kernel

private theorem ok_root_7_10_7_b28_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_8.r.l.v).add T3_7.r.l.v).add T4_10.l.l.v).add T5_7.l.l.v) T1_1.r.l T2_8.r.l T3_7.r.l T4_10.l.l T5_7.l.l suffix12311 = some suffix12344 := by decide +kernel

private theorem ok_root_7_10_7_b28_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_8.r.l.v).add T3_7.r.l.v).add T4_10.l.l.v).add T5_7.l.r.v) T1_1.r.l T2_8.r.l T3_7.r.l T4_10.l.l T5_7.l.r suffix12344 = some suffix12377 := by decide +kernel

private theorem ok_root_7_10_7_b28_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_8.r.l.v).add T3_7.r.l.v).add T4_10.l.r.v).add T5_7.l.l.v) T1_1.r.l T2_8.r.l T3_7.r.l T4_10.l.r T5_7.l.l suffix12377 = some suffix12410 := by decide +kernel

private theorem ok_root_7_10_7_b28_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_8.r.l.v).add T3_7.r.l.v).add T4_10.l.r.v).add T5_7.l.r.v) T1_1.r.l T2_8.r.l T3_7.r.l T4_10.l.r T5_7.l.r suffix12410 = some suffix12443 := by decide +kernel

private theorem ok_root_7_10_7_b28_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_8.r.l.v).add T3_7.r.r.v).add T4_10.l.l.v).add T5_7.l.l.v) T1_1.r.l T2_8.r.l T3_7.r.r T4_10.l.l T5_7.l.l suffix12443 = some suffix12476 := by decide +kernel

private theorem ok_root_7_10_7_b28_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_8.r.l.v).add T3_7.r.r.v).add T4_10.l.l.v).add T5_7.l.r.v) T1_1.r.l T2_8.r.l T3_7.r.r T4_10.l.l T5_7.l.r suffix12476 = some suffix12509 := by decide +kernel

private theorem ok_root_7_10_7_b28_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_8.r.l.v).add T3_7.r.r.v).add T4_10.l.r.v).add T5_7.l.l.v) T1_1.r.l T2_8.r.l T3_7.r.r T4_10.l.r T5_7.l.l suffix12509 = some suffix12542 := by decide +kernel

private theorem ok_root_7_10_7_b28_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_8.r.l.v).add T3_7.r.r.v).add T4_10.l.r.v).add T5_7.l.r.v) T1_1.r.l T2_8.r.l T3_7.r.r T4_10.l.r T5_7.l.r suffix12542 = some suffix12575 := by decide +kernel

private theorem ok_root_7_10_7_b28_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_8.r.r.v).add T3_7.r.l.v).add T4_10.l.l.v).add T5_7.l.l.v) T1_1.r.l T2_8.r.r T3_7.r.l T4_10.l.l T5_7.l.l suffix12575 = some suffix12608 := by decide +kernel

private theorem ok_root_7_10_7_b28_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_8.r.r.v).add T3_7.r.l.v).add T4_10.l.l.v).add T5_7.l.r.v) T1_1.r.l T2_8.r.r T3_7.r.l T4_10.l.l T5_7.l.r suffix12608 = some suffix12641 := by decide +kernel

private theorem ok_root_7_10_7_b28_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_8.r.r.v).add T3_7.r.l.v).add T4_10.l.r.v).add T5_7.l.l.v) T1_1.r.l T2_8.r.r T3_7.r.l T4_10.l.r T5_7.l.l suffix12641 = some suffix12674 := by decide +kernel

private theorem ok_root_7_10_7_b28_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_8.r.r.v).add T3_7.r.l.v).add T4_10.l.r.v).add T5_7.l.r.v) T1_1.r.l T2_8.r.r T3_7.r.l T4_10.l.r T5_7.l.r suffix12674 = some suffix12707 := by decide +kernel

private theorem ok_root_7_10_7_b28_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_8.r.r.v).add T3_7.r.r.v).add T4_10.l.l.v).add T5_7.l.l.v) T1_1.r.l T2_8.r.r T3_7.r.r T4_10.l.l T5_7.l.l suffix12707 = some suffix12739 := by decide +kernel

private theorem ok_root_7_10_7_b28_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_8.r.r.v).add T3_7.r.r.v).add T4_10.l.l.v).add T5_7.l.r.v) T1_1.r.l T2_8.r.r T3_7.r.r T4_10.l.l T5_7.l.r suffix12739 = some suffix12772 := by decide +kernel

private theorem ok_root_7_10_7_b28_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_8.r.r.v).add T3_7.r.r.v).add T4_10.l.r.v).add T5_7.l.l.v) T1_1.r.l T2_8.r.r T3_7.r.r T4_10.l.r T5_7.l.l suffix12772 = some suffix12805 := by decide +kernel

private theorem ok_root_7_10_7_b28_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_8.r.r.v).add T3_7.r.r.v).add T4_10.l.r.v).add T5_7.l.r.v) T1_1.r.l T2_8.r.r T3_7.r.r T4_10.l.r T5_7.l.r suffix12805 = some suffix12838 := by decide +kernel

private theorem ok_root_7_10_7_b28_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_8.r.l.v).add T3_7.r.l.v).add T4_10.l.l.v).add T5_7.l.l.v) T1_1.r.r T2_8.r.l T3_7.r.l T4_10.l.l T5_7.l.l suffix12838 = some suffix12871 := by decide +kernel

private theorem ok_root_7_10_7_b28_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_8.r.l.v).add T3_7.r.l.v).add T4_10.l.l.v).add T5_7.l.r.v) T1_1.r.r T2_8.r.l T3_7.r.l T4_10.l.l T5_7.l.r suffix12871 = some suffix12901 := by decide +kernel

private theorem ok_root_7_10_7_b28_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_8.r.l.v).add T3_7.r.l.v).add T4_10.l.r.v).add T5_7.l.l.v) T1_1.r.r T2_8.r.l T3_7.r.l T4_10.l.r T5_7.l.l suffix12901 = some suffix12933 := by decide +kernel

private theorem ok_root_7_10_7_b28_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_8.r.l.v).add T3_7.r.l.v).add T4_10.l.r.v).add T5_7.l.r.v) T1_1.r.r T2_8.r.l T3_7.r.l T4_10.l.r T5_7.l.r suffix12933 = some suffix12963 := by decide +kernel

private theorem ok_root_7_10_7_b28_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_8.r.l.v).add T3_7.r.r.v).add T4_10.l.l.v).add T5_7.l.l.v) T1_1.r.r T2_8.r.l T3_7.r.r T4_10.l.l T5_7.l.l suffix12963 = some suffix12964 := by decide +kernel

private theorem ok_root_7_10_7_b28_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_8.r.l.v).add T3_7.r.r.v).add T4_10.l.l.v).add T5_7.l.r.v) T1_1.r.r T2_8.r.l T3_7.r.r T4_10.l.l T5_7.l.r suffix12964 = some suffix12965 := by decide +kernel

private theorem ok_root_7_10_7_b28_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_8.r.l.v).add T3_7.r.r.v).add T4_10.l.r.v).add T5_7.l.l.v) T1_1.r.r T2_8.r.l T3_7.r.r T4_10.l.r T5_7.l.l suffix12965 = some suffix12998 := by decide +kernel

private theorem ok_root_7_10_7_b28_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_8.r.l.v).add T3_7.r.r.v).add T4_10.l.r.v).add T5_7.l.r.v) T1_1.r.r T2_8.r.l T3_7.r.r T4_10.l.r T5_7.l.r suffix12998 = some suffix12999 := by decide +kernel

private theorem ok_root_7_10_7_b28_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_8.r.r.v).add T3_7.r.l.v).add T4_10.l.l.v).add T5_7.l.l.v) T1_1.r.r T2_8.r.r T3_7.r.l T4_10.l.l T5_7.l.l suffix12999 = some suffix13026 := by decide +kernel

private theorem ok_root_7_10_7_b28_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_8.r.r.v).add T3_7.r.l.v).add T4_10.l.l.v).add T5_7.l.r.v) T1_1.r.r T2_8.r.r T3_7.r.l T4_10.l.l T5_7.l.r suffix13026 = some suffix13059 := by decide +kernel

private theorem ok_root_7_10_7_b28_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_8.r.r.v).add T3_7.r.l.v).add T4_10.l.r.v).add T5_7.l.l.v) T1_1.r.r T2_8.r.r T3_7.r.l T4_10.l.r T5_7.l.l suffix13059 = some suffix13090 := by decide +kernel

private theorem ok_root_7_10_7_b28_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_8.r.r.v).add T3_7.r.l.v).add T4_10.l.r.v).add T5_7.l.r.v) T1_1.r.r T2_8.r.r T3_7.r.l T4_10.l.r T5_7.l.r suffix13090 = some suffix13123 := by decide +kernel

private theorem ok_root_7_10_7_b28_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_8.r.r.v).add T3_7.r.r.v).add T4_10.l.l.v).add T5_7.l.l.v) T1_1.r.r T2_8.r.r T3_7.r.r T4_10.l.l T5_7.l.l suffix13123 = some suffix13137 := by decide +kernel

private theorem ok_root_7_10_7_b28_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_8.r.r.v).add T3_7.r.r.v).add T4_10.l.l.v).add T5_7.l.r.v) T1_1.r.r T2_8.r.r T3_7.r.r T4_10.l.l T5_7.l.r suffix13137 = some suffix13163 := by decide +kernel

private theorem ok_root_7_10_7_b28_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_8.r.r.v).add T3_7.r.r.v).add T4_10.l.r.v).add T5_7.l.l.v) T1_1.r.r T2_8.r.r T3_7.r.r T4_10.l.r T5_7.l.l suffix13163 = some suffix13195 := by decide +kernel

private theorem ok_root_7_10_7_b28_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_8.r.r.v).add T3_7.r.r.v).add T4_10.l.r.v).add T5_7.l.r.v) T1_1.r.r T2_8.r.r T3_7.r.r T4_10.l.r T5_7.l.r suffix13195 = some suffix13228 := by decide +kernel

private theorem ok_root_7_10_7_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_8.r.v).add T3_7.r.v).add T4_10.l.v).add T5_7.l.v) T1_1.r T2_8.r T3_7.r T4_10.l T5_7.l suffix12310 = some suffix13228 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_1.r T2_8.r T3_7.r T4_10.l T5_7.l suffix12311 = some suffix13228
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12838)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12575)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12443)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12377)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12344)
            · exact ok_root_7_10_7_b28_b0
            · exact ok_root_7_10_7_b28_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12410)
            · exact ok_root_7_10_7_b28_b2
            · exact ok_root_7_10_7_b28_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12509)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12476)
            · exact ok_root_7_10_7_b28_b4
            · exact ok_root_7_10_7_b28_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12542)
            · exact ok_root_7_10_7_b28_b6
            · exact ok_root_7_10_7_b28_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12707)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12641)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12608)
            · exact ok_root_7_10_7_b28_b8
            · exact ok_root_7_10_7_b28_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12674)
            · exact ok_root_7_10_7_b28_b10
            · exact ok_root_7_10_7_b28_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12772)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12739)
            · exact ok_root_7_10_7_b28_b12
            · exact ok_root_7_10_7_b28_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12805)
            · exact ok_root_7_10_7_b28_b14
            · exact ok_root_7_10_7_b28_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12999)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12963)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12901)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12871)
            · exact ok_root_7_10_7_b28_b16
            · exact ok_root_7_10_7_b28_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12933)
            · exact ok_root_7_10_7_b28_b18
            · exact ok_root_7_10_7_b28_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12965)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12964)
            · exact ok_root_7_10_7_b28_b20
            · exact ok_root_7_10_7_b28_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12998)
            · exact ok_root_7_10_7_b28_b22
            · exact ok_root_7_10_7_b28_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13123)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13059)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13026)
            · exact ok_root_7_10_7_b28_b24
            · exact ok_root_7_10_7_b28_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13090)
            · exact ok_root_7_10_7_b28_b26
            · exact ok_root_7_10_7_b28_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13163)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13137)
            · exact ok_root_7_10_7_b28_b28
            · exact ok_root_7_10_7_b28_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13195)
            · exact ok_root_7_10_7_b28_b30
            · exact ok_root_7_10_7_b28_b31

private theorem ok_root_7_10_7_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_8.r.v).add T3_7.r.v).add T4_10.l.v).add T5_7.r.v) T1_1.r T2_8.r T3_7.r T4_10.l T5_7.r suffix13228 = some suffix13372 := by decide +kernel

private theorem ok_root_7_10_7_b30_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_8.r.l.v).add T3_7.r.l.v).add T4_10.r.l.v).add T5_7.l.l.v) T1_1.r.l T2_8.r.l T3_7.r.l T4_10.r.l T5_7.l.l suffix13373 = some suffix13406 := by decide +kernel

private theorem ok_root_7_10_7_b30_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_8.r.l.v).add T3_7.r.l.v).add T4_10.r.l.v).add T5_7.l.r.v) T1_1.r.l T2_8.r.l T3_7.r.l T4_10.r.l T5_7.l.r suffix13406 = some suffix13436 := by decide +kernel

private theorem ok_root_7_10_7_b30_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_8.r.l.v).add T3_7.r.l.v).add T4_10.r.r.v).add T5_7.l.l.v) T1_1.r.l T2_8.r.l T3_7.r.l T4_10.r.r T5_7.l.l suffix13436 = some suffix13454 := by decide +kernel

private theorem ok_root_7_10_7_b30_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_8.r.l.v).add T3_7.r.l.v).add T4_10.r.r.v).add T5_7.l.r.v) T1_1.r.l T2_8.r.l T3_7.r.l T4_10.r.r T5_7.l.r suffix13454 = some suffix13465 := by decide +kernel

private theorem ok_root_7_10_7_b30_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_8.r.l.v).add T3_7.r.r.v).add T4_10.r.l.v).add T5_7.l.l.v) T1_1.r.l T2_8.r.l T3_7.r.r T4_10.r.l T5_7.l.l suffix13465 = some suffix13498 := by decide +kernel

private theorem ok_root_7_10_7_b30_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_8.r.l.v).add T3_7.r.r.v).add T4_10.r.l.v).add T5_7.l.r.v) T1_1.r.l T2_8.r.l T3_7.r.r T4_10.r.l T5_7.l.r suffix13498 = some suffix13531 := by decide +kernel

private theorem ok_root_7_10_7_b30_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_8.r.l.v).add T3_7.r.r.v).add T4_10.r.r.v).add T5_7.l.l.v) T1_1.r.l T2_8.r.l T3_7.r.r T4_10.r.r T5_7.l.l suffix13531 = some suffix13548 := by decide +kernel

private theorem ok_root_7_10_7_b30_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_8.r.l.v).add T3_7.r.r.v).add T4_10.r.r.v).add T5_7.l.r.v) T1_1.r.l T2_8.r.l T3_7.r.r T4_10.r.r T5_7.l.r suffix13548 = some suffix13549 := by decide +kernel

private theorem ok_root_7_10_7_b30_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_8.r.r.v).add T3_7.r.l.v).add T4_10.r.l.v).add T5_7.l.l.v) T1_1.r.l T2_8.r.r T3_7.r.l T4_10.r.l T5_7.l.l suffix13549 = some suffix13582 := by decide +kernel

private theorem ok_root_7_10_7_b30_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_8.r.r.v).add T3_7.r.l.v).add T4_10.r.l.v).add T5_7.l.r.v) T1_1.r.l T2_8.r.r T3_7.r.l T4_10.r.l T5_7.l.r suffix13582 = some suffix13615 := by decide +kernel

private theorem ok_root_7_10_7_b30_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_8.r.r.v).add T3_7.r.l.v).add T4_10.r.r.v).add T5_7.l.l.v) T1_1.r.l T2_8.r.r T3_7.r.l T4_10.r.r T5_7.l.l suffix13615 = some suffix13641 := by decide +kernel

private theorem ok_root_7_10_7_b30_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_8.r.r.v).add T3_7.r.l.v).add T4_10.r.r.v).add T5_7.l.r.v) T1_1.r.l T2_8.r.r T3_7.r.l T4_10.r.r T5_7.l.r suffix13641 = some suffix13671 := by decide +kernel

private theorem ok_root_7_10_7_b30_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_8.r.r.v).add T3_7.r.r.v).add T4_10.r.l.v).add T5_7.l.l.v) T1_1.r.l T2_8.r.r T3_7.r.r T4_10.r.l T5_7.l.l suffix13671 = some suffix13704 := by decide +kernel

private theorem ok_root_7_10_7_b30_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_8.r.r.v).add T3_7.r.r.v).add T4_10.r.l.v).add T5_7.l.r.v) T1_1.r.l T2_8.r.r T3_7.r.r T4_10.r.l T5_7.l.r suffix13704 = some suffix13737 := by decide +kernel

private theorem ok_root_7_10_7_b30_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_8.r.r.v).add T3_7.r.r.v).add T4_10.r.r.v).add T5_7.l.l.v) T1_1.r.l T2_8.r.r T3_7.r.r T4_10.r.r T5_7.l.l suffix13737 = some suffix13766 := by decide +kernel

private theorem ok_root_7_10_7_b30_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_8.r.r.v).add T3_7.r.r.v).add T4_10.r.r.v).add T5_7.l.r.v) T1_1.r.l T2_8.r.r T3_7.r.r T4_10.r.r T5_7.l.r suffix13766 = some suffix13799 := by decide +kernel

private theorem ok_root_7_10_7_b30_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_8.r.l.v).add T3_7.r.l.v).add T4_10.r.l.v).add T5_7.l.l.v) T1_1.r.r T2_8.r.l T3_7.r.l T4_10.r.l T5_7.l.l suffix13799 = some suffix13818 := by decide +kernel

private theorem ok_root_7_10_7_b30_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_8.r.l.v).add T3_7.r.l.v).add T4_10.r.l.v).add T5_7.l.r.v) T1_1.r.r T2_8.r.l T3_7.r.l T4_10.r.l T5_7.l.r suffix13818 = some suffix13834 := by decide +kernel

private theorem ok_root_7_10_7_b30_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_8.r.l.v).add T3_7.r.l.v).add T4_10.r.r.v).add T5_7.l.l.v) T1_1.r.r T2_8.r.l T3_7.r.l T4_10.r.r T5_7.l.l suffix13834 = some suffix13835 := by decide +kernel

private theorem ok_root_7_10_7_b30_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_8.r.l.v).add T3_7.r.l.v).add T4_10.r.r.v).add T5_7.l.r.v) T1_1.r.r T2_8.r.l T3_7.r.l T4_10.r.r T5_7.l.r suffix13835 = some suffix13836 := by decide +kernel

private theorem ok_root_7_10_7_b30_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_8.r.l.v).add T3_7.r.r.v).add T4_10.r.l.v).add T5_7.l.l.v) T1_1.r.r T2_8.r.l T3_7.r.r T4_10.r.l T5_7.l.l suffix13836 = some suffix13837 := by decide +kernel

private theorem ok_root_7_10_7_b30_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_8.r.l.v).add T3_7.r.r.v).add T4_10.r.l.v).add T5_7.l.r.v) T1_1.r.r T2_8.r.l T3_7.r.r T4_10.r.l T5_7.l.r suffix13837 = some suffix13838 := by decide +kernel

private theorem ok_root_7_10_7_b30_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_8.r.l.v).add T3_7.r.r.v).add T4_10.r.r.v).add T5_7.l.l.v) T1_1.r.r T2_8.r.l T3_7.r.r T4_10.r.r T5_7.l.l suffix13838 = some suffix13839 := by decide +kernel

private theorem ok_root_7_10_7_b30_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_8.r.l.v).add T3_7.r.r.v).add T4_10.r.r.v).add T5_7.l.r.v) T1_1.r.r T2_8.r.l T3_7.r.r T4_10.r.r T5_7.l.r suffix13839 = some suffix13840 := by decide +kernel

private theorem ok_root_7_10_7_b30_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_8.r.r.v).add T3_7.r.l.v).add T4_10.r.l.v).add T5_7.l.l.v) T1_1.r.r T2_8.r.r T3_7.r.l T4_10.r.l T5_7.l.l suffix13840 = some suffix13861 := by decide +kernel

private theorem ok_root_7_10_7_b30_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_8.r.r.v).add T3_7.r.l.v).add T4_10.r.l.v).add T5_7.l.r.v) T1_1.r.r T2_8.r.r T3_7.r.l T4_10.r.l T5_7.l.r suffix13861 = some suffix13892 := by decide +kernel

private theorem ok_root_7_10_7_b30_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_8.r.r.v).add T3_7.r.l.v).add T4_10.r.r.v).add T5_7.l.l.v) T1_1.r.r T2_8.r.r T3_7.r.l T4_10.r.r T5_7.l.l suffix13892 = some suffix13893 := by decide +kernel

private theorem ok_root_7_10_7_b30_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_8.r.r.v).add T3_7.r.l.v).add T4_10.r.r.v).add T5_7.l.r.v) T1_1.r.r T2_8.r.r T3_7.r.l T4_10.r.r T5_7.l.r suffix13893 = some suffix13894 := by decide +kernel

private theorem ok_root_7_10_7_b30_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_8.r.r.v).add T3_7.r.r.v).add T4_10.r.l.v).add T5_7.l.l.v) T1_1.r.r T2_8.r.r T3_7.r.r T4_10.r.l T5_7.l.l suffix13894 = some suffix13923 := by decide +kernel

private theorem ok_root_7_10_7_b30_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_8.r.r.v).add T3_7.r.r.v).add T4_10.r.l.v).add T5_7.l.r.v) T1_1.r.r T2_8.r.r T3_7.r.r T4_10.r.l T5_7.l.r suffix13923 = some suffix13956 := by decide +kernel

private theorem ok_root_7_10_7_b30_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_8.r.r.v).add T3_7.r.r.v).add T4_10.r.r.v).add T5_7.l.l.v) T1_1.r.r T2_8.r.r T3_7.r.r T4_10.r.r T5_7.l.l suffix13956 = some suffix13957 := by decide +kernel

private theorem ok_root_7_10_7_b30_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_8.r.r.v).add T3_7.r.r.v).add T4_10.r.r.v).add T5_7.l.r.v) T1_1.r.r T2_8.r.r T3_7.r.r T4_10.r.r T5_7.l.r suffix13957 = some suffix13958 := by decide +kernel

private theorem ok_root_7_10_7_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_8.r.v).add T3_7.r.v).add T4_10.r.v).add T5_7.l.v) T1_1.r T2_8.r T3_7.r T4_10.r T5_7.l suffix13372 = some suffix13958 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_1.r T2_8.r T3_7.r T4_10.r T5_7.l suffix13373 = some suffix13958
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13799)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13549)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13465)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13436)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13406)
            · exact ok_root_7_10_7_b30_b0
            · exact ok_root_7_10_7_b30_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13454)
            · exact ok_root_7_10_7_b30_b2
            · exact ok_root_7_10_7_b30_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13531)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13498)
            · exact ok_root_7_10_7_b30_b4
            · exact ok_root_7_10_7_b30_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13548)
            · exact ok_root_7_10_7_b30_b6
            · exact ok_root_7_10_7_b30_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13671)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13615)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13582)
            · exact ok_root_7_10_7_b30_b8
            · exact ok_root_7_10_7_b30_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13641)
            · exact ok_root_7_10_7_b30_b10
            · exact ok_root_7_10_7_b30_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13737)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13704)
            · exact ok_root_7_10_7_b30_b12
            · exact ok_root_7_10_7_b30_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13766)
            · exact ok_root_7_10_7_b30_b14
            · exact ok_root_7_10_7_b30_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13840)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13836)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13834)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13818)
            · exact ok_root_7_10_7_b30_b16
            · exact ok_root_7_10_7_b30_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13835)
            · exact ok_root_7_10_7_b30_b18
            · exact ok_root_7_10_7_b30_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13838)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13837)
            · exact ok_root_7_10_7_b30_b20
            · exact ok_root_7_10_7_b30_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13839)
            · exact ok_root_7_10_7_b30_b22
            · exact ok_root_7_10_7_b30_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13894)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13892)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13861)
            · exact ok_root_7_10_7_b30_b24
            · exact ok_root_7_10_7_b30_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13893)
            · exact ok_root_7_10_7_b30_b26
            · exact ok_root_7_10_7_b30_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13956)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13923)
            · exact ok_root_7_10_7_b30_b28
            · exact ok_root_7_10_7_b30_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13957)
            · exact ok_root_7_10_7_b30_b30
            · exact ok_root_7_10_7_b30_b31

private theorem ok_root_7_10_7_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_8.r.v).add T3_7.r.v).add T4_10.r.v).add T5_7.r.v) T1_1.r T2_8.r T3_7.r T4_10.r T5_7.r suffix13958 = some suffix14059 := by decide +kernel

private theorem ok_root_7_10_7 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_1.v).add T2_8.v).add T3_7.v).add T4_10.v).add T5_7.v) T1_1 T2_8 T3_7 T4_10 T5_7 suffix7922 = some suffix14059 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_1 T2_8 T3_7 T4_10 T5_7 suffix7923 = some suffix14059
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11592)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8592)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8163)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8081)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8080)
            · exact ok_root_7_10_7_b0
            · exact ok_root_7_10_7_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8162)
            · exact ok_root_7_10_7_b2
            · exact ok_root_7_10_7_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8439)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8438)
            · exact ok_root_7_10_7_b4
            · exact ok_root_7_10_7_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8591)
            · exact ok_root_7_10_7_b6
            · exact ok_root_7_10_7_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9555)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9117)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9107)
            · exact ok_root_7_10_7_b8
            · exact ok_root_7_10_7_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9545)
            · exact ok_root_7_10_7_b10
            · exact ok_root_7_10_7_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10572)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10501)
            · exact ok_root_7_10_7_b12
            · exact ok_root_7_10_7_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11490)
            · exact ok_root_7_10_7_b14
            · exact ok_root_7_10_7_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11877)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11668)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11665)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11664)
            · exact ok_root_7_10_7_b16
            · exact ok_root_7_10_7_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11668)
            · exact ok_root_7_10_7_b18
            · exact ok_root_7_10_7_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11844)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11841)
            · exact ok_root_7_10_7_b20
            · exact ok_root_7_10_7_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11876)
            · exact ok_root_7_10_7_b22
            · exact ok_root_7_10_7_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12310)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12187)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12178)
            · exact ok_root_7_10_7_b24
            · exact ok_root_7_10_7_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12305)
            · exact ok_root_7_10_7_b26
            · exact ok_root_7_10_7_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13372)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13228)
            · exact ok_root_7_10_7_b28
            · exact ok_root_7_10_7_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13958)
            · exact ok_root_7_10_7_b30
            · exact ok_root_7_10_7_b31

private theorem ok_root_7_10_8 : run_root_7_10 T5_8 suffix14059 = some suffix14061 := by decide +kernel

private theorem ok_root_7_10_9 : run_root_7_10 T5_9 suffix14061 = some suffix14061 := by decide +kernel

private theorem ok_root_7_10_10 : run_root_7_10 T5_10 suffix14061 = some suffix14061 := by decide +kernel

private theorem ok_root_7_10_11 : run_root_7_10 T5_11 suffix14061 = some suffix14061 := by decide +kernel

private theorem ok_root_7_10 : run_root_7 T4_10 suffix3226 = some suffix14061 := by
  have h12 : allH [] run_root_7_10 suffix14061 = some suffix14061 := rfl
  have h11 := prepend (f := run_root_7_10) ok_root_7_10_11 h12
  have h10 := prepend (f := run_root_7_10) ok_root_7_10_10 h11
  have h9 := prepend (f := run_root_7_10) ok_root_7_10_9 h10
  have h8 := prepend (f := run_root_7_10) ok_root_7_10_8 h9
  have h7 := prepend (f := run_root_7_10) ok_root_7_10_7 h8
  have h6 := prepend (f := run_root_7_10) ok_root_7_10_6 h7
  have h5 := prepend (f := run_root_7_10) ok_root_7_10_5 h6
  have h4 := prepend (f := run_root_7_10) ok_root_7_10_4 h5
  have h3 := prepend (f := run_root_7_10) ok_root_7_10_3 h4
  have h2 := prepend (f := run_root_7_10) ok_root_7_10_2 h3
  have h1 := prepend (f := run_root_7_10) ok_root_7_10_1 h2
  have h0 := prepend (f := run_root_7_10) ok_root_7_10_0 h1
  exact h0

private theorem ok_root_7_11 : run_root_7 T4_11 suffix14061 = some suffix14124 := by decide +kernel

private theorem ok_root_7 : run_root T3_7 suffix138 = some suffix14124 := by
  have h12 : allH [] run_root_7 suffix14124 = some suffix14124 := rfl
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
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_1.v).add T2_8.v).add T3_8.v).add v.v) T1_1 T2_8 T3_8 v L5

private theorem ok_root_8_0 : run_root_8 T4_0 suffix14124 = some suffix14125 := by decide +kernel

private theorem ok_root_8_1 : run_root_8 T4_1 suffix14125 = some suffix14125 := by decide +kernel

private theorem ok_root_8_2 : run_root_8 T4_2 suffix14125 = some suffix14126 := by decide +kernel

private theorem ok_root_8_3 : run_root_8 T4_3 suffix14126 = some suffix14128 := by decide +kernel

private theorem ok_root_8_4 : run_root_8 T4_4 suffix14128 = some suffix14130 := by decide +kernel

private theorem ok_root_8_5 : run_root_8 T4_5 suffix14130 = some suffix14132 := by decide +kernel

private theorem ok_root_8_6 : run_root_8 T4_6 suffix14132 = some suffix14134 := by decide +kernel

private theorem ok_root_8_7 : run_root_8 T4_7 suffix14134 = some suffix14134 := by decide +kernel

private theorem ok_root_8_8 : run_root_8 T4_8 suffix14134 = some suffix14135 := by decide +kernel

private theorem ok_root_8_9 : run_root_8 T4_9 suffix14135 = some suffix14172 := by decide +kernel

private theorem ok_root_8_10 : run_root_8 T4_10 suffix14172 = some suffix14405 := by decide +kernel

private theorem ok_root_8_11 : run_root_8 T4_11 suffix14405 = some suffix14415 := by decide +kernel

private theorem ok_root_8 : run_root T3_8 suffix14124 = some suffix14415 := by
  have h12 : allH [] run_root_8 suffix14415 = some suffix14415 := rfl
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

private theorem ok_root_9 : run_root T3_9 suffix14415 = some suffix14461 := by decide +kernel

private noncomputable def run_root_10 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_1.v).add T2_8.v).add T3_10.v).add v.v) T1_1 T2_8 T3_10 v L5

private theorem ok_root_10_0 : run_root_10 T4_0 suffix14461 = some suffix14461 := by decide +kernel

private theorem ok_root_10_1 : run_root_10 T4_1 suffix14461 = some suffix14461 := by decide +kernel

private theorem ok_root_10_2 : run_root_10 T4_2 suffix14461 = some suffix14461 := by decide +kernel

private theorem ok_root_10_3 : run_root_10 T4_3 suffix14461 = some suffix14462 := by decide +kernel

private theorem ok_root_10_4 : run_root_10 T4_4 suffix14462 = some suffix14464 := by decide +kernel

private theorem ok_root_10_5 : run_root_10 T4_5 suffix14464 = some suffix14468 := by decide +kernel

private theorem ok_root_10_6 : run_root_10 T4_6 suffix14468 = some suffix14476 := by decide +kernel

private theorem ok_root_10_7 : run_root_10 T4_7 suffix14476 = some suffix14479 := by decide +kernel

private theorem ok_root_10_8 : run_root_10 T4_8 suffix14479 = some suffix14482 := by decide +kernel

private theorem ok_root_10_9 : run_root_10 T4_9 suffix14482 = some suffix14658 := by decide +kernel

private theorem ok_root_10_10 : run_root_10 T4_10 suffix14658 = some suffix14788 := by decide +kernel

private theorem ok_root_10_11 : run_root_10 T4_11 suffix14788 = some suffix14790 := by decide +kernel

private theorem ok_root_10 : run_root T3_10 suffix14461 = some suffix14790 := by
  have h12 : allH [] run_root_10 suffix14790 = some suffix14790 := rfl
  have h11 := prepend (f := run_root_10) ok_root_10_11 h12
  have h10 := prepend (f := run_root_10) ok_root_10_10 h11
  have h9 := prepend (f := run_root_10) ok_root_10_9 h10
  have h8 := prepend (f := run_root_10) ok_root_10_8 h9
  have h7 := prepend (f := run_root_10) ok_root_10_7 h8
  have h6 := prepend (f := run_root_10) ok_root_10_6 h7
  have h5 := prepend (f := run_root_10) ok_root_10_5 h6
  have h4 := prepend (f := run_root_10) ok_root_10_4 h5
  have h3 := prepend (f := run_root_10) ok_root_10_3 h4
  have h2 := prepend (f := run_root_10) ok_root_10_2 h3
  have h1 := prepend (f := run_root_10) ok_root_10_1 h2
  have h0 := prepend (f := run_root_10) ok_root_10_0 h1
  exact h0

private theorem ok_root_11 : run_root T3_11 suffix14790 = some suffix14833 := by decide +kernel

private theorem ok_root : top3L cfg t2cfg (leafLH labs2 labT2 408) ((cfg.W0.add T1_1.v).add T2_8.v) T1_1 T2_8 L3 L4 L5 suffix0 = some suffix14833 := by
  have h12 : allH [] run_root suffix14833 = some suffix14833 := rfl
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
theorem checked : subL cfg t2cfg (leafLH labs2 labT2 408) T1_1 T2_8 L3 L4 L5 hints = true :=
  congrArg Option.isSome ok_root

#print axioms checked
run_cmd do
  for ax in ← Lean.collectAxioms ``checked do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do throwError "unexpected axiom {ax}"

end NoFourMUBs.KernelAtlas.X.SC175.Replay01_08

namespace NoFourMUBs.KernelAtlas.X.SC175
open NoFourMUBs.KernelAtlas
theorem sub2_1_8 : subL cfg t2cfg (leafLH labs2 labT2 408) T1_1 T2_8 L3 L4 L5 hs_1_8 = true := by
  rw [Replay01_08.original]
  exact Replay01_08.checked
#print axioms sub2_1_8
run_cmd do
  for ax in ← Lean.collectAxioms ``sub2_1_8 do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"
end NoFourMUBs.KernelAtlas.X.SC175
